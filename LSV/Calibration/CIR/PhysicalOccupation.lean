/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PhysicalFlux

/-!
# Occupation form of the physical equation for any selected curve
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (Cylinder Model point measurable_point)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}

namespace Reference.Curve
variable {F : Reference D P μ} (L : F.Curve)


open LSV.Interval (measurable_cylinderPoint)

theorem characteristics :
    Integrable (Physical.price D L.p) ((D.model P).occupation L.p) ∧
    Integrable (D.data P).b ((D.model P).occupation L.p) ∧
    Integrable (fun w => (D.data P).eta w^2) ((D.model P).occupation L.p) ∧
    Integrable (fun w => (D.data P).rho w * (D.data P).eta w * Real.sqrt (Physical.price D L.p w)) ((D.model P).occupation L.p) := by
  obtain ⟨hx,hb,hy,hm⟩ := L.generator_fluxes
  obtain ⟨he,he'⟩ := L.effective_fluxes
  have hv : Measurable (Physical.price D L.p) :=
    (Physical.variance_measurable D L.measurable).comp measurable_cylinderPoint
  exact ⟨((D.model P).integrable_occupation L.measurable L.nonnegative _ hv).mpr (hx.congr he),
    ((D.model P).integrable_occupation L.measurable L.nonnegative _ (D.data P).mb).mpr hb,
    ((D.model P).integrable_occupation L.measurable L.nonnegative _ ((D.data P).meta'.pow_const 2)).mpr hy,
    ((D.model P).integrable_occupation L.measurable L.nonnegative _ (((D.data P).mrho.mul (D.data P).meta').mul hv.sqrt)).mpr
      (hm.congr he')⟩


theorem rhs_eq (f : smoothCompactTests)
    {t : ℝ} (ht : t ∈ Icc 0 (D.data P).T) :
    (D.data P).rhs μ L.p f t = V5.Tests.value f μ +
      ∫ w in Model.past t, Physical.action D P L.p f w ∂(D.model P).occupation L.p := by
  have hm : MeasurableSet (Model.past t) := measurable_fst measurableSet_Ioc
  apply congrArg (V5.Tests.value f μ + ·)
  rw [Model.total_integral _ (L.current f) ht,Model.occupation,
    setIntegral_map hm (Physical.action_measurable D P L.measurable f).aestronglyMeasurable
      measurable_point.aemeasurable,restrict_withDensity (measurable_point hm),
    integral_withDensity_ofReal _ _ L.measurable.aemeasurable (ae_of_all _ L.nonnegative)]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [L.current_eq f] with z hz
  rw [Physical.action_eq]
  exact hz


theorem balance (he : L.Balanced) (f : smoothCompactTests) {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    V5.Tests.value f (L.ν t) = V5.Tests.value f μ +
      ∫ w in Model.past t, Physical.action D P L.p f w ∂(D.model P).occupation L.p :=
  (he f t ht).trans (L.rhs_eq f ht)
end Reference.Curve

end
end LSV.Calibration.CIR
