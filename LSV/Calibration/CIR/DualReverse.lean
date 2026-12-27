/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualBudget

/-!
# Reversing the primal flow on the active interval
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}


def back (t : ℝ) := -(1/16)-t
def rev (f : Field) : Field := fun z => f (back z.1,z.2)

theorem back_mem (ht : t ∈ dates) : back t ∈ dates :=
  ⟨by unfold back; linarith [ht.2],by unfold back; linarith [ht.1]⟩

theorem rev_bdd (hf : Bdd f) : Bdd (rev f) :=
  hf.comp (p := fun z => (back z.1,z.2)) (by unfold back; fun_prop)

theorem mirror (w : Line) : (∫ t in dates, w (back t)) = ∫ t in dates, w t := by
  unfold dates time back
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1/16:ℝ) ≤ 0),
    ← intervalIntegral.integral_of_le (by norm_num : -(1/16:ℝ) ≤ 0),
    intervalIntegral.integral_comp_sub_left w,sub_zero,sub_self]

theorem rev_norm (hf : Bdd f) (hp : 0 ≤ p) :
    moment domain (rev f) p = moment domain f p :=
  time_eq (on_compact (power_bdd (rev_bdd hf) hp) domain_compact)
    (on_compact (power_bdd hf hp) domain_compact) fun x _ => mirror (fun s => |f (s,x)|^p)

theorem reversed (U : Flow) (x : ℝ) :
    Primitive (fun t => rev U.u (t,x)) (fun t => -rev U.p (t,x)) := by
  refine primitive (((rev_bdd U.bp).vertical x _ _).neg) fun t ht => ?_
  have hi := U.dt _ (date_in (back_mem ht)) 0 (by norm_num [time]) x
  rw [intervalIntegral.integral_neg]
  unfold rev back
  dsimp only
  rw [intervalIntegral.integral_comp_sub_left (fun s => U.p (s,x)),sub_self]
  unfold back at hi
  linarith only [hi]

def base (A : Field) (s : ℝ) := A (back (max (-(1/16)) s),0)

theorem base_eq (A : Field) (ht : t ∈ dates) : base A t = A (back t,0) := by
  rw [base,max_eq_right ht.1]

theorem base_bdd (ha : Bdd A) : Bdd (frozen (base A)) :=
  ha.comp (p := fun z => (back (max (-(1/16)) z.1),0)) (by unfold back; fun_prop)

theorem base_in (h : Regular m M L U A) (s : ℝ) (hs : s ∈ time 1) : base A s ∈ Icc m M :=
  h.diffusion _ ⟨date_in (back_mem ⟨le_max_left _ s,max_le (by norm_num) hs.2⟩),
    by norm_num [space]⟩

def cutWeight (z : Pt) : ℝ := min 1 (max 0 ((-z.1)*(z.2*(1/4-z.2))))

theorem cut_bdd : Bdd cutWeight := by
  refine ⟨by unfold cutWeight; fun_prop,1,one_pos.le,fun z => ?_⟩
  rw [cutWeight,abs_of_nonneg (le_min one_pos.le (le_max_left _ _))]
  exact min_le_left _ _

theorem cut_eq (ht : t ∈ dates) (hx : x ∈ half) :
    cutWeight (t,x) = (-t)*(x*(1/4-x)) := by
  have hx₀ := hx.1
  have hx₁ := hx.2
  have hp := neg_nonneg.mpr ht.2
  have hn := sub_nonneg.mpr hx₁
  refine (congrArg (min 1) (max_eq_right (by positivity : 0 ≤ -t*(x*(1/4-x))))).trans
    (min_eq_right ?_)
  calc
    -t*(x*(1/4-x)) ≤ 1*(1*1) := by gcongr <;> linarith [ht.1]
    _ = 1 := by norm_num

def slope (U : Flow) : Field := fun z => cutWeight z * rev U.g z

theorem slope_bdd (U : Flow) : Bdd (slope U) := cut_bdd.mul (rev_bdd U.bg)

theorem slope_cont (U : Flow) : Continuous (slope U) := by
  exact Continuous.mul (show Continuous cutWeight by unfold cutWeight; fun_prop)
    (U.cg.comp (f := fun z : Pt => (back z.1,z.2)) (by unfold back; fun_prop))

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
