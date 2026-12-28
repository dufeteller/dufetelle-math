/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.BoundedScalarItoExponentialMartingale
import LSV.VariableBracketItoMultiplier
import LSV.StrongExistence.ScalarStoppedItoData

/-! A bounded scalar exponential built from actual same-driver brackets. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.OriginalLSVCoefficientValues

/-- With a bounded continuous log state and drift equal to minus half of its
quadratic density, the actual bracket integral gives a true exponential martingale. -/
theorem IsFiniteBracketEnergyItoIntegral.exponential_martingale
    {d : OriginalLSVCoefficientValues} {hT : 0 < d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    (hc : relativeCompletedFiltration μ ℱ = ℱ)
    {W U : Icc (0 : ℝ) d.T → Ω → ℝ} {θ : ℝ → Ω → ℝ}
    (hW : Martingale W ℱ μ) (hWc : ∀ w, Continuous (W · w)) (hW₂ : ∀ t, MemLp (W t) 2 μ)
    (hθm : Measurable (Function.uncurry θ))
    (hθi : Integrable (fun w : Ω × ℝ => θ w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))))
    (hθn : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), 0 ≤ θ w.2 w.1)
    (hWq : Martingale (fun t w => (W t w)^2-d.bracketDensityPrimitive θ t w) ℱ μ)
    (hU : IsStronglyProgressive ℱ U)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (X : BoundedScalarItoData μ ℱ R L)
    (hX : d.IsFiniteBracketEnergyItoIntegral hT.le μ ℱ W θ (d.progressiveRealExtension hT.le U) X.mart)
    (hXc : ∀ w, Continuous (X.state · w)) (hXs : ∀ w t, |X.state t w| ≤ R)
    (hq : ∀ r w, (d.progressiveRealExtension hT.le U r w)^2*θ r w = (X.diff r w)^2)
    {Amax : ℝ} (hAmax : 0 ≤ Amax)
    (hA : ∀ᵐ w ∂μ, ∀ t : Icc (0 : ℝ) d.T, |∫ r in Ioc 0 t.val,(X.diff r w)^2| ≤ Amax)
    (hDrift : ∀ᵐ z : Ω × ℝ ∂μ.prod (volume.restrict (Ioc 0 d.T)), X.drift z.2 z.1 = -(X.diff z.2 z.1)^2/2) :
    Martingale (fun t w => Real.exp (X.state t w)) ℱ μ := by
  let G (t : Icc (0 : ℝ) d.T) (w : Ω) := Real.exp (X.state t w)
  have hGp : IsStronglyProgressive ℱ G := fun t => Real.continuous_exp.comp_stronglyMeasurable
    ((X.adapted.isStronglyProgressive_of_continuous hXc) t)
  have hGb (w : Ω) (t : Icc (0 : ℝ) d.T) : |G t w| ≤ Real.exp R := by
    change |Real.exp (X.state t w)| ≤ _
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (abs_le.mp (hXs w t)).2
  obtain ⟨N,_,hN,hNI,hNq,hMN⟩ := hX.exists_bounded_multiplier_with_compensators (hT := hT) hc
    hW hWc hW₂ hθm hθi hθn hWq hU X.is_mart G hGp hGb
  have hq' (r : ℝ) (w : Ω) : (U (scalarTimeClamp d.T hT.le r) w)^2*θ r w = (X.diff r w)^2 := hq r w
  have hClock := timeLaw_energy_primitive_continuous_monotone μ d.T hT.le X.diff X.square_diff
  exact X.exponential_martingale_of_compensators hT.le μ ℱ hR hL _ hN hNI.integral_memLp
    (by simpa only [progressiveRealExtension,G,hq'] using hNq)
    (by simpa only [progressiveRealExtension,G,hq'] using hMN) hAmax
    ((hClock.and hA).mono (fun _ hw => ⟨hw.1.1,hw.1.2,hw.2⟩)) hDrift

end LSV.OriginalLSVCoefficientValues
