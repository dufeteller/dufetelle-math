/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualReverse

/-!
# Cancellation of the time boundary in the adjoint pairing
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

variable {V : Flow} {q : ℝ}

def edgeWeight (z : Pt) := 16 * cutWeight (-(1/16),z.2)

theorem edge_eq (t : ℝ) (hx : x ∈ half) :
    edgeWeight (t,x) = x*(1/4-x) := by
  rw [edgeWeight,cut_eq (by norm_num [dates,time] : -(1/16:ℝ) ∈ dates) hx]
  ring

def balance (U V : Flow) : Field := fun z =>
  cutWeight z * (rev U.u z*V.p z - rev U.p z*V.u z) - edgeWeight z*(rev U.u z*V.u z)

theorem balance_bdd (U V : Flow) : Bdd (balance U V) := by
  have he : Bdd edgeWeight := (Bdd.const _).mul
    (cut_bdd.comp (p := fun z => (-(1/16),z.2)) (by fun_prop))
  exact (cut_bdd.mul (((rev_bdd U.bu).mul V.bp).sub ((rev_bdd U.bp).mul V.bu))).sub
    (he.mul ((rev_bdd U.bu).mul V.bu))

theorem Profile.cancel_time (h : Profile a V F) (U : Flow) (hx : x ∈ half) :
    (∫ s in dates, balance U V (s,x)) = 0 := by
  have hu := reversed U x
  have hv := time_primitive V x
  let d := x*(1/4-x)
  let r (s : ℝ) := -s*d
  have hr : ContDiff ℝ 1 r := by unfold r; fun_prop
  have hh : Primitive (fun s => r s*(rev U.u (s,x)*V.u (s,x)))
      (fun s => balance U V (s,x)) := by
    refine ⟨hr.contDiffOn.absolutelyContinuousOnInterval.fun_mul
      (hu.ac.fun_mul hv.ac),?_⟩
    filter_upwards [hu.deriv,hv.deriv,ae_restrict_mem (show MeasurableSet dates from
      measurableSet_Icc)] with s h₁ h₂ hs
    have h₃ : HasDerivAt r (-(1:ℝ)*d) s := (hasDerivAt_id' s).neg.mul_const d
    convert h₃.fun_mul (h₁.fun_mul h₂) using 1
    all_goals first | rfl | (rw [balance,cut_eq hs hx,edge_eq _ hx]; unfold r d; ring)
  rw [hh.integral,h.initial]
  simp [r]

theorem Profile.pair_time (h : Profile a V F) (U : Flow) :
    (∫ z in domain, Dual.slope U z*F z + balance U V z) = ∫ z in domain, Dual.slope U z*F z := by
  have hi := on_compact (balance_bdd U V) domain_compact
  have he := time_eq hi (on_compact (Bdd.const 0) domain_compact)
    (fun x hx => by simpa using h.cancel_time U hx)
  rw [integral_add (on_compact ((slope_bdd U).mul h.bounded) domain_compact) hi,he]
  simp

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
