/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DualPrimitive

/-!
# Time identity for the qth power of a periodic adjoint field
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 170000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
open Morrey (on_compact zoom_bdd power_bdd)
namespace InteriorLp

variable {m M L B r R p K ε t : ℝ} {U : Flow} {A f g : Field} {z : Pt}

namespace Dual

variable {a b v w : ℝ → ℝ} {k x y : ℝ}

variable {F G : Field} {n : ℤ}


theorem Profile.initial (h : Profile a U F) (x : ℝ) : U.u (-(1/16),x) = 0 := by
  have he (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) (-(1/16))) : U.p (t,x) = 0 := by
    have hu : t ∈ time 1 := ⟨ht.1.le,by linarith [ht.2]⟩
    have hv : (fun y => U.v (t,y)) = fun _ => 0 := by
      funext y
      rw [h.flux _ hu,h.slope _ hu ht.2,h.force _ hu ht.2,mul_zero,add_zero]
    have hd := U.dv t x
    rw [hv] at hd
    exact hd.unique (hasDerivAt_const _ _)
  have hl : (-1:ℝ) ∈ time 1 := by norm_num [time]
  have hh := U.dt _ hl _ (by norm_num [time] : -(1/16:ℝ) ∈ time 1) x
  rw [h.start _ hl (by norm_num),sub_zero,intervalIntegral.integral_of_le (by norm_num),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,setIntegral_eq_zero_of_forall_eq_zero he] at hh
  exact hh

def reaction (U : Flow) (p : ℝ) (z : Pt) :=
  -z.1 * (p*signed p (U.u z) * U.p z)

theorem signed_bdd (U : Flow) (hp : 2 < p) : Bdd (fun z => signed p (U.u z)) :=
  (power_bdd U.bu (sub_nonneg.mpr hp.le)).mul U.bu

theorem reaction_int (U : Flow) (hp : 2 < p) : IntegrableOn (reaction U p) domain := by
  have hh := ((Bdd.const p).mul (signed_bdd U hp)).mul U.bp
  exact (hh.integrable_weight (w := fun z => -z.1) (by fun_prop) 1).mono_set
    (prod_mono (Icc_subset_Icc_left (by norm_num)) (Icc_subset_Icc (by norm_num) (by norm_num)))

theorem Profile.power_time (h : Profile a U F) (hp : 2 < p) (x : ℝ) :
    (∫ t in dates, |U.u (t,x)|^p) = ∫ t in dates, reaction U p (t,x) := by
  have hi := time_primitive U x
  have hh : Primitive (fun t => t*|U.u (t,x)|^p)
      (fun t => |U.u (t,x)|^p - reaction U p (t,x)) := by
    have ht : ContDiff ℝ 1 (fun t : ℝ => t) := contDiff_id
    have ha := compose_ac (b := fun u : ℝ => |u|^p) hi.ac (power_smooth hp)
    have hb := ht.contDiffOn (s := uIcc (-(1/16:ℝ)) 0)
    have hc := (hb.absolutelyContinuousOnInterval (a := -(1/16)) (b := 0)).fun_mul ha
    refine ⟨hc,?_⟩
    filter_upwards [hi.deriv] with t hd
    have he := (hasDerivAt_abs_rpow _ (by linarith : 1 < p)).comp t hd
    convert (hasDerivAt_id' t).fun_mul he using 1
    all_goals first | rfl | (simp only [reaction,signed,Function.comp_apply]; ring)
  have hu := hh.integral
  have : IsFiniteMeasure (volume.restrict dates) := by unfold dates time; infer_instance
  have hii : IntegrableOn (fun t => |U.u (t,x)|^p) dates :=
    (power_bdd U.bu (by linarith : 0 ≤ p)).integrable (p := fun s => (s,x)) (by fun_prop)
  have hij : IntegrableOn (fun t => reaction U p (t,x)) dates := by
    have hb := ((Bdd.const p).mul (signed_bdd U hp)).mul U.bp
    exact IntegrableOn.continuousOn_mul (g := fun s => -s) (by fun_prop)
      (hb.integrable (p := fun s => (s,x)) (by fun_prop)) isCompact_Icc
  rw [integral_sub hii hij,h.initial,abs_zero,zero_rpow (by linarith : p ≠ 0)] at hu
  linarith

end Dual

end InteriorLp

end
end LSV.Calibration.CIR
