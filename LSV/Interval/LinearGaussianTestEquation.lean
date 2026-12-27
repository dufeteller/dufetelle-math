/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.LinearACTestEquation
import LSV.SpatialGaussianTestHeat

/-! Adapted from LSV.Classical.WholeSpaceGaussianTestEquation for a normalized linear curve. -/

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace Interval.LinearCurve
variable {T : ℝ} {hT : 0 < T}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : LinearCurve hT μ₀)

/-- Gaussian time-dependent tests in the weak equation of the actual
whole-space LSV law. The additional Laplacian follows from differentiation
under the integral and integration by parts; no time-dependent weak
identity or heat equation is an input. -/
theorem law_equation_gaussian_test (H : C.Equation)
    (R : ℝ) (hR : R∈Icc 0 T) (ε : ℝ) (hε : 0<ε)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫z,spatialGaussianTest (ε*(1+R)) φ z ∂(C.law R : Measure (ℝ×ℝ)))=
      (∫z,spatialGaussianTest ε φ z ∂(μ₀ : Measure (ℝ×ℝ)))+
      (∫s in 0..R,∫z,ε/2*(
        spatialGaussianTest (ε*(1+s)) (partialX (partialX φ)) z+
        spatialGaussianTest (ε*(1+s)) (partialY (partialY φ)) z)
          ∂(C.law s : Measure (ℝ×ℝ)))+
      ∫s in 0..R,∫z,∑i : Fin 4,
        spatialGeneratorJet (spatialGaussianTest (ε*(1+s)) φ) i z*
          C.generatorFluxVector i (s,z) := by
  have hh:=C.law_equation_AC_within H R hR (spatialGaussianACTest R ε hε φ hφ hc)
  change (∫z,spatialGaussianTimeTest ε φ (R,z) ∂(C.law R : Measure (ℝ×ℝ)))=
    (∫z,spatialGaussianTimeTest ε φ (0,z) ∂(μ₀ : Measure (ℝ×ℝ)))+
    (∫s in 0..R,∫z,spatialGaussianTimeRate ε φ (s,z) ∂(C.law s : Measure (ℝ×ℝ)))+
    ∫s in 0..R,∫z,∑i : Fin 4,
      spatialGeneratorJet (fun y=>spatialGaussianTimeTest ε φ (s,y)) i z*
        C.generatorFluxVector i (s,z) at hh
  simp only [spatialGaussianTimeTest,add_zero,mul_one] at hh
  rw [hh]
  congr 2
  rw [intervalIntegral.integral_of_le hR.1,intervalIntegral.integral_of_le hR.1]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  apply integral_congr_ae
  exact ae_of_all _ (fun z=>spatialGaussianTimeRate_heat ε hε φ hφ hc s hs.1.le z)

end Interval.LinearCurve
end
end LSV
