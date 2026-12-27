/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.JointPaths

/-!
# One-dimensional estimates for the localized occupation energy
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}


theorem finite (hu : Continuous u) : Integrable u (space R) := hu.integrableOn_Icc

theorem fundamental (hR : 0 ≤ R) (hf : Continuous f) (hd : ∀ x, HasDerivAt u (f x) x) :
    (∫ x, f x ∂space R) = u R - u (-R) := by
  rw [space,Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (neg_le_self hR)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hf.intervalIntegrable _ _)

theorem parts (hR : 0 ≤ R) (hf : Continuous f) (hg : Continuous g)
    (hu : ∀ x, HasDerivAt u (f x) x) (hv : ∀ x, HasDerivAt v (g x) x)
    (hl : u (-R) = 0) (hr : u R = 0) :
    (∫ x, u x*g x ∂space R) = -(∫ x, f x*v x ∂space R) := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have hd : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have he := fundamental (u := fun x => u x*v x) (f := fun x => f x*v x+u x*g x)
    hR ((hf.mul hd).add (hc.mul hg)) (fun x => (hu x).mul (hv x))
  erw [integral_add (finite (hf.mul hd)) (finite (hc.mul hg)),hl,hr,zero_mul,zero_mul,sub_self] at he
  exact eq_neg_of_add_eq_zero_right he

theorem height (hf : Continuous f) (hu : ∀ x, HasDerivAt u (f x) x)
    (hl : u (-R) = 0) (hx : x ∈ Icc (-R) R) :
    u x ≤ ∫ y, |f y| ∂space R := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u) (fun y _ => hu y)
    (hf.intervalIntegrable (-R) x)
  rw [intervalIntegral.integral_of_le hx.1,hl,sub_zero] at he
  refine (le_abs_self _).trans ?_
  rw [← he,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_measure (Measure.restrict_mono
      ((Ioc_subset_Ioc_right hx.2).trans Ioc_subset_Icc_self) le_rfl)
      (ae_of_all _ fun _ => norm_nonneg _) (finite hf.norm))

theorem absorb (hc : 0 < c) (K x : ℝ) :
    K*|x| ≤ c*x^2 + K^2/(4*c) := by
  have he : 4*c*(K^2/(4*c)) = K^2 := mul_div_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 4*c by positivity)
  nlinarith only [sq_nonneg (2*c*|x|-K),he,
    show (2*c*|x|-K)^2 = 4*c^2*x^2-4*c*|x| *K+K^2 by
      rw [sub_sq,mul_pow,sq_abs]; ring]

theorem cost (hc : 0 < c) (hf : Continuous f) (K x : ℝ) :
    K * |x| * (∫ y, |f y| ∂space R) ≤
      c * x^2 * (∫ y, f y^2 ∂space R) +
        ∫ _ : ℝ, K^2/(4*c) ∂space R := by
  erw [← integral_const_mul,← integral_const_mul,← integral_add
    ((finite (hf.pow 2)).const_mul _) (integrable_const _)]
  refine integral_mono ((finite hf.abs).const_mul _) (((finite (hf.pow 2)).const_mul _).add
    (integrable_const _)) fun y => ?_
  simp only [Pi.pow_apply]
  simpa only [abs_mul,mul_pow,mul_assoc] using absorb hc K (x*f y)

end InteriorDensity


end
end LSV.Calibration.CIR
