/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CenteredPeriodicMomentIdentity

/-! The inverse budget on the centered joint density is exactly the
same inverse variance moment on the periodic rectangle. -/

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace LSV.OriginalLSVCoefficientValues

theorem periodicEntropyFamily_centered_inverse_variance_lintegral
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    (lam : ℝ) (hlam : 0 ≤ lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (n : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    let E := d.periodicEntropyFamily hT lam hlam μ₀
    let g := d.classicalScalarCurve hT n lam hlam μ₀
    let p := d.periodicEntropyFamilyDensity hT lam hlam μ₀ n
    let V := originalVarianceApproximation d.T n d.ell
    ∀ᵐ t ∂compactTimeMeasure d.T,
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (p (t,z))*ENNReal.ofReal |(V (t,z))⁻¹|^β) =
      ∫⁻ z, ENNReal.ofReal (((g.timeV (t,z))⁻¹)^β*(E.limit n).density (t,z))
        ∂rectangleMeasure g.initial.Lx g.initial.Ly := by
  intro E g p V
  have hP : ∀ᵐ t ∂compactTimeMeasure d.T, ∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,
      0 ≤ (E.limit n).density (t,z) :=
    Measure.ae_ae_of_ae_prod ((E.limit n).nonnegative.filter_mono
      (ae_mono (E.systems n).occupationBase_le))
  filter_upwards [hP] with t hp
  let U := fun z : ℝ × ℝ => ENNReal.ofReal |(V (t,z))⁻¹|^β
  have hVc : Continuous V := Real.continuous_exp.comp
    ((originalLogVarianceApproximation_properties d.T d.ell d.ell_measurable d.ell_subquadratic).1 n).continuous
  have hUm : Measurable U := ((continuous_abs.measurable.comp
    (hVc.measurable.comp (measurable_const.prodMk measurable_id)).inv).ennreal_ofReal).pow_const β
  have he := (E.systems n).centeredDensity_lintegral (E.limit n) t U hUm
  change (∫⁻ z, ENNReal.ofReal (p (t,z))*U z) = _ at he
  rw [he]
  apply lintegral_congr_ae
  filter_upwards [hp] with z hpz
  have hLx : g.initial.Lx/2 = driftTorusRadius n := by change 2*driftTorusRadius n/2=_; ring
  have hLy : g.initial.Ly/2 = driftTorusRadius n := by change 2*driftTorusRadius n/2=_; ring
  have hV : V (t,(z.1-g.initial.Lx/2,z.2-g.initial.Ly/2)) = g.timeV (t,z) := by
    change _ = (d.rectangleCoefficients n t).V z
    rw [hLx,hLy,(d.rectangleCoefficients_identification n t).2.2.2.1,
      (d.periodicCoefficients_identification n t).2.2.2.2.2.1]
  have hV₀ : 0 ≤ (g.timeV (t,z))⁻¹ := inv_nonneg.mpr ((g.coeff t).pV z).le
  dsimp only [U]
  rw [hV,abs_of_nonneg hV₀,ENNReal.ofReal_rpow_of_nonneg hV₀ hβ,
    ENNReal.ofReal_mul (Real.rpow_nonneg hV₀ _),mul_comm]

end LSV.OriginalLSVCoefficientValues
