/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MellinTime
import LSV.Calibration.CIR.ReciprocalPairing
import LSV.ConditionalCenteredRootEstimate

/-!
# Conditional Jensen with a time-dependent weight and real exponents
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)


variable {f : ℝ → ℝ} {a : Field}

theorem conditional_power (hp : 1 ≤ p) (hf : Measurable f) (hn : ∀ y > 0, 0 ≤ f y)
    (ha : Measurable a)
    (he : ∀ z, U.h.Fibre z → (∫ y, f y*U.h.conditional (z,y) ∂ray) = a z)
    (hi : Budget (D.model P).cylinder (fun z => z.1.1^m*(f z.2^p*U.h.p z)) K) :
    (∀ᵐ z ∂U.law, Integrable (fun y => f y*U.h.conditional (z,y)) ray) ∧
    Budget U.law (fun z => a z^p) K := by
  let G (z : ℝ × ℝ) := ∫ y, z.1^m*(f y^p*U.h.p (z,y)) ∂ray
  have hg : Integrable G (D.model P).base := hi.integrable.integral_prod_left
  have h : ∀ᵐ z ∂(D.model P).base, Integrable (fun y => f y*U.h.conditional (z,y)) ray ∧
      ‖U.F.q.q z*(z.1^U.F.m*a z^p)‖ ≤ G z := by
    filter_upwards [U.h.fibres,hi.integrable.prod_right_ae,Sequence.Limit.dates D P]
      with z hz h₁ ht
    have hh := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (pow_pos ht.1 m).ne')
      (fun y => f y^p*U.h.p (z,y))).mp h₁
    have hj : Integrable (fun y => f y^p*U.h.conditional (z,y)) ray :=
      (hh.div_const (U.F.q.q z)).congr (ae_of_all _ fun _ => mul_div_assoc ..)
    have hu : Integrable (fun y => f y*U.h.conditional (z,y)) ray := by
      refine (hz.density.fun_add hj).mono'
        (hf.mul (U.h.conditional_measurable.comp
          (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hb := hn y hy
      rw [Real.norm_of_nonneg (mul_nonneg hb (hz.nonnegative _)),← one_add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hz.nonnegative _)
      rcases le_total (f y) 1 with h|h
      · exact h.trans (le_add_of_nonneg_right (rpow_nonneg hb _))
      exact ((rpow_one _).symm.le.trans (rpow_le_rpow_of_exponent_le h hp)).trans (le_add_of_nonneg_left zero_le_one)
    refine ⟨hu,?_⟩
    have hv : (fun y => |f y|^p*U.h.conditional (z,y)) =ᵐ[ray]
        (fun y => f y^p*U.h.conditional (z,y)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [abs_of_nonneg (hn _ hy)]
    have hb := conditional_signed_mean_power_bound ray _ f 1 p one_pos hp hz.density
      (ae_of_all _ hz.nonnegative) hz.mass hu (hj.congr hv.symm)
    have hs : 0 ≤ a z := by
      rw [← he z hz]
      exact integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy =>
        mul_nonneg (hn _ hy) (hz.nonnegative _))
    rw [div_one,he z hz,abs_of_nonneg hs,one_mul,integral_congr_ae hv] at hb
    simp only [Sequence.Limit.conditional,← mul_div_assoc,integral_div] at hb
    unfold G
    rw [U.power,Real.norm_of_nonneg (mul_nonneg hz.positive.le
      (mul_nonneg (pow_nonneg ht.1.le _) (rpow_nonneg hs _))),integral_const_mul,
      mul_left_comm,mul_comm (U.F.q.q z)]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hz.positive).mp hb) (pow_nonneg ht.1.le _)
  have he' := h.mono fun _ hz => hz.2
  refine ⟨U.F.paid_ac.ae_le (U.F.prices_ac.ae_le (h.mono fun _ hz => hz.1)),?_,?_⟩
  · rw [law,(U.F.paid_transfer _).1,Sequence.prices,
      (Fisher.density_transfer U.F.q U.F.equation.1 _).1,← Sequence.base_plane D P]
    exact hg.mono' (U.F.q.measurable.mul ((measurable_fst.pow_const U.F.m).mul
      (ha.pow_const p))).aestronglyMeasurable he'
  rw [law,(U.F.paid_transfer _).2,Sequence.prices,
    (Fisher.density_transfer U.F.q U.F.equation.1 _).2,← Sequence.base_plane D P]
  have hb := hi.upper
  rw [integral_prod _ hi.integrable] at hb
  exact (le_abs_self _).trans ((norm_integral_le_of_norm_le hg he').trans hb)
theorem conditional_inverse (hp : 1 ≤ p) (hp' : p < P.ν) (hm : P.ν ≤ m) :
    (∀ᵐ z ∂U.law, U.Reverse z) ∧
    Budget U.law (fun z => U.reverse z ^ p) (D.T*mellinCost P D.T p m) := by
  refine U.conditional_power (f := fun y => y⁻¹) hp measurable_id.inv
    (fun _ hy => (inv_pos.mpr hy).le) U.reverse_meas (fun _ _ => rfl) ?_
  have hi := U.inverse_cylinder (zero_lt_one.trans_le hp) hp' hm
  have he : (fun z : Cylinder => z.1.1^m*(z.2^(-p)*U.h.p z)) =ᵐ[(D.model P).cylinder]
      fun z => z.1.1^m*((z.2⁻¹)^p*U.h.p z) := by
    filter_upwards [(D.model P).ae_domain] with z hz
    have hu : 0 ≤ z.2 := hz.2.le
    rw [inv_rpow hu,rpow_neg hu]
  exact ⟨hi.integrable.congr he,(integral_congr_ae he.symm).le.trans hi.upper⟩

theorem conditional_positive (hp : 1 ≤ p)
    (hi : Budget (D.model P).cylinder (fun z => z.2^p*U.h.p z) K) :
    Budget U.law (fun z => U.M z ^ p) (D.T^m*K) := by
  refine (U.conditional_power (f := fun y => y) hp measurable_id (fun _ hy => hy.le)
    U.M_meas (fun _ hz => hz.average) ?_).2
  obtain ⟨hj,hb⟩ := (hi.scale (pow_nonneg D.pos.le m)).dominate
    ((measurable_fst.fst.pow_const m).mul
      ((measurable_snd.pow_const p).mul U.h.measurable)).aestronglyMeasurable (by
        filter_upwards [(D.model P).ae_domain] with z hz
        have ht : z.1.1 ∈ Icc 0 D.T := hz.1
        have hu : 0 ≤ z.2 := hz.2.le
        have hh := mul_nonneg (rpow_nonneg hu p) (U.h.nonnegative z)
        simp only [Pi.mul_apply]
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg ht.1 _) hh)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 _) hh)
  exact ⟨hj,(le_abs_self _).trans hb⟩

end Quadratic.Construction
end
end LSV.Calibration.CIR
