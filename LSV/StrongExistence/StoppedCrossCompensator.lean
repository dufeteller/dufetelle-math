/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.LocalizedStoppedBracketDensity

/-! Stopping the continuous mixed compensator on the same pair of drivers. -/

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

/-- A common bounded stopping time restricts the actual mixed bracket
density by the same indicator on both conductors. -/
theorem continuous_cross_compensator_stopped
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W B : Icc (0 : ℝ) d.T → Ω → ℝ) (c : ℝ → Ω → ℝ)
    (hWc : ∀ ω, Continuous (W · ω)) (hBc : ∀ ω, Continuous (B · ω))
    (hci : ∀ ω, IntegrableOn (c · ω) (Ioc 0 d.T))
    (hC : Martingale (fun t ω => W t ω * B t ω - d.bracketDensityPrimitive c t ω) ℱ μ)
    (τ : Ω → Icc (0 : ℝ) d.T)
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop (Icc (0 : ℝ) d.T)))) :
    Martingale (fun t ω => W (min t (τ ω)) ω * B (min t (τ ω)) ω -
      d.bracketDensityPrimitive (d.stoppedBracketDensity c τ) t ω) ℱ μ := by
  have hc (ω : Ω) : Continuous (fun t : Icc (0 : ℝ) d.T => d.bracketDensityPrimitive c t ω) := by
    have hi : IntervalIntegrable (c · ω) volume 0 d.T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 (hci ω)
    have hcont : ContinuousOn (fun t => ∫ s in 0..t, c s ω) (Icc 0 d.T) := by
      simpa only [uIcc_of_le hT.le] using
        intervalIntegral.continuousOn_primitive_interval' hi (a := 0) left_mem_uIcc
    have hh := hcont.comp_continuous continuous_subtype_val (fun t => t.property)
    convert hh using 1
    funext t
    exact (intervalIntegral.integral_of_le t.property.1).symm
  have hs := d.continuous_martingale_stopped hT μ ℱ _ hC
    (fun ω => ((hWc ω).mul (hBc ω)).sub (hc ω)) τ hτ
  simpa only [stoppedBracketDensity_primitive] using hs

end LSV.OriginalLSVCoefficientValues
