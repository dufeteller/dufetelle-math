/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MorreyPrice

/-!
# Change of variables for a flux merely measurable in time
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}


variable {R : ℝ}

theorem power_bdd (hf : Bdd f) (hp : 0 ≤ p) : Bdd (fun w => |f w|^p) := by
  obtain ⟨C,hC,h⟩ := hf.bound
  refine ⟨(continuous_abs.measurable.comp hf.meas).pow_const _,C^p,by positivity,fun w => ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) (h w) hp

theorem on_compact (hf : Bdd f) {E : Set Pt} (h : IsCompact E) : IntegrableOn f E := by
  have : IsFiniteMeasure (volume.restrict E) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact h.measure_lt_top⟩
  exact hf.integrable measurable_id

theorem zoom_bdd (z : Pt) (hr : 0 < r) (hR : 0 < R) (hf : Bdd f) :
    (∫ w in rect z (r*R), f w) = r^3 * ∫ w in cylinder R, f (zoom z r w) := by
  have hi : IntegrableOn f (rect z (r*R)) (volume.prod volume) :=
    on_compact hf (rect_compact z (r*R))
  have hj : IntegrableOn (fun w => f (zoom z r w)) (cylinder R) (volume.prod volume) :=
    on_compact (hf.comp (zoom_cont z r).measurable) (cylinder_compact R)
  have he (t : ℝ) :
      r * (∫ x in space R, f (zoom z r (t,x))) =
        ∫ x in Icc (z.2-r*R) (z.2+r*R), f (z.1+r^2*t,x) := by
    have h := intervalIntegral.smul_integral_comp_add_mul (a := -R) (b := R)
      (fun x => f (z.1+r^2*t,x)) r z.2
    rw [mul_neg,← sub_eq_add_neg,smul_eq_mul,intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_of_le (by nlinarith : z.2-r*R ≤ z.2+r*R),
      ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at h
    exact h
  erw [setIntegral_prod _ hi,setIntegral_prod _ hj]
  rw [show r^3 = r^2*r by ring,mul_assoc,← integral_const_mul]
  simp_rw [he]
  have h := intervalIntegral.smul_integral_comp_add_mul (a := -(R^2)) (b := 0)
    (fun t => ∫ x in Icc (z.2-r*R) (z.2+r*R), f (t,x)) (r^2) z.1
  rw [mul_neg,← sub_eq_add_neg,mul_zero,add_zero,← mul_pow,smul_eq_mul,
    intervalIntegral.integral_of_le (neg_nonpos.mpr (sq_nonneg R)),
    intervalIntegral.integral_of_le (sub_le_self _ (sq_nonneg _)),
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at h
  exact h.symm


end Morrey

end
end LSV.Calibration.CIR
