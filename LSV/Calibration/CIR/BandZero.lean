/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.BandCost

/-!
# Vanishing of the stopped cash difference from positive-time estimates
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace BandTest

open ProbabilityTheory OriginalLSVCoefficientValues

theorem difference_zero
    (d : OriginalLSVCoefficientValues) (hT : 0 ≤ d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (D : Icc (0 : ℝ) d.T → Ω → ℝ) (q : ℝ → Ω → ℝ)
    (hD : Martingale D ℱ μ)
    (hQ : Martingale (fun t o => (D t o)^2 - d.bracketDensityPrimitive q t o) ℱ μ)
    (hqm : Measurable (fun w : Ω × ℝ => q w.2 w.1))
    (hqi : Integrable (fun w : Ω × ℝ => q w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hc : ∀ o, Continuous (D · o)) (R : ℝ) (hR : 0 ≤ R)
    (hb : ∀ᵐ o ∂μ, ∀ t, |D t o| ≤ R) (h0 : ∀ᵐ o ∂μ, D ⟨0, le_rfl, hT⟩ o = 0)
    (hG : ∀ s t : Icc (0 : ℝ) d.T, 0 < s.val → s ≤ t →
      Small (μ.prod (volume.restrict (Ioc s.val t.val)))
        (fun w => D (scalarTimeClamp d.T hT w.2) w.1) (fun w => q w.2 w.1)) :
    ∀ᵐ o ∂μ, ∀ t, D t o = 0 := by
  let X : Ω → C(Icc (0 : ℝ) d.T, ℝ) := fun o => ⟨fun t => D t o, hc o⟩
  have hX : Measurable X := ContinuousMap.measurable_iff_eval.2 (fun t =>
    ((hD.stronglyAdapted t).mono (ℱ.le t)).measurable)
  have he := continuous_paths_ae_eq_of_positive_time_contraction μ hT X (fun _ => 0) hX
    measurable_const h0 (fun _ => R) (integrable_const R)
    (hb.mono (fun _ h t => by simpa only [X, ContinuousMap.coe_mk, ContinuousMap.zero_apply, sub_zero] using h t))
    (fun s t hs hst => by
      simpa only [X, ContinuousMap.coe_mk, ContinuousMap.zero_apply, sub_zero] using
        contraction (hG s t hs hst) (hD.integrable t) (hD.integrable s)
          (fun ε _ => d.bounded_martingale_ito_expectation hT μ ℱ D q hD hQ hqm hqi hc R hR hb
            s t hst (test ε) (smooth ε)))
  exact he.mono (fun o h t => congrArg (fun u : C(Icc (0 : ℝ) d.T, ℝ) => u t) h)
end BandTest

end
end LSV.Calibration.CIR
