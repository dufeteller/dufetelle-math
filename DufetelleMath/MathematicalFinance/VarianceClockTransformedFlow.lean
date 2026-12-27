/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.VarianceClockItoNoise
import DufetelleMath.MathematicalFinance.DissipativeLampertiFlow

/-! Adapted Lamperti solutions driven by the actual variance-clock Itô noise. -/

open LSV MeasureTheory ProbabilityTheory Set

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- For a continuous nonnegative adapted factor, a deterministic height
and a common unit-clock driver, the dissipative transformed spot equation
has a measurable continuous adapted solution with its genuine Itô noise. -/
theorem exists_varianceClock_transformed_spot
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0 : ℝ) d.T → Ω → ℝ) (hW : Martingale W ℱ μ)
    (hWsq : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW₂ : ∀ t, MemLp (W t) 2 μ) (hWc : ∀ ω, Continuous (W · ω))
    (u : C(Icc (0 : ℝ) d.T, ℝ)) (V : Ω → C(Icc (0 : ℝ) d.T, ℝ)) (hVm : Measurable V)
    (hVa : StronglyAdapted ℱ (fun t ω => V ω t))
    (hV₀ : ∀ ω t, 0 ≤ V ω t) (hV : ∀ t, Integrable (fun ω => V ω t) μ)
    {m : ℝ} (hMean : ∀ t, (∫ ω, V ω t ∂μ) ≤ m)
    (z₀ : Ω → ℝ) (hz₀ : StronglyMeasurable[ℱ ⟨0,le_rfl,hT.le⟩] z₀)
    {a a' : ℝ → ℝ} (hDa : ∀ z, HasDerivAt a (a' z) z)
    (hCa' : Continuous a') (hSign : ∀ z, 0 ≤ a' z)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, |a x-a y| ≤ L*|x-y|) (hBound : ∀ x, |a x| ≤ B) :
    let ℱc := relativeCompletedFiltration μ ℱ
    ∃ J Z : Ω → C(Icc (0 : ℝ) d.T, ℝ),
      Measurable J ∧ Martingale (fun t ω => J ω t) ℱc μ ∧
      d.IsFiniteEnergyItoIntegral hT.le μ ℱc W
        (d.progressiveRealExtension hT.le (fun t ω => u t*Real.sqrt (V ω t))) (fun t ω => J ω t) ∧
      Measurable Z ∧ StronglyAdapted ℱc (fun t ω => Z ω t) ∧
      ∀ ω t, Z ω t = z₀ ω + J ω t - ∫ s in (0 : ℝ)..(t : ℝ),
        (u (scalarTimeClamp d.T hT.le s))^2 * V ω (scalarTimeClamp d.T hT.le s) *
          a (Z ω (scalarTimeClamp d.T hT.le s)) := by
  intro ℱc
  have hℱ : ∀ t, ℱ t ≤ ℱc t := le_relativeCompletedFiltration μ ℱ
  obtain ⟨J,hJm,hJM,hJI⟩ := exists_varianceClock_Ito_noise d hT μ ℱ W hW hWsq hW₂ hWc u
    (fun t ω => V ω t) (hVa.isStronglyProgressive_of_continuous (fun ω => (V ω).continuous))
    (fun t => ae_of_all _ (fun ω => hV₀ ω t)) hV hMean
  let source := fun ω => ContinuousMap.const _ (z₀ ω)+J ω
  let c := fun ω => u ^ 2 * V ω
  have hsₐ : StronglyAdapted ℱc (fun t ω => source ω t) := by
    intro t
    have hst : (⟨0,le_rfl,hT.le⟩ : Icc (0 : ℝ) d.T) ≤ t := t.2.1
    exact (hz₀.mono ((ℱ.mono hst).trans (hℱ t))).add (hJM.stronglyAdapted t)
  have hsm : Measurable source :=
    ContinuousMap.measurable_iff_eval.mpr (fun t => ((hsₐ t).mono (ℱc.le t)).measurable)
  have hcm : Measurable c := measurable_const.mul hVm
  have hcₐ : StronglyAdapted ℱc (fun t ω => c ω t) := by
    intro t
    change StronglyMeasurable[ℱc t] (fun ω => (u t)^2 * V ω t)
    exact (stronglyMeasurable_const (b := (u t)^2)).mul ((hVa t).mono (hℱ t))
  have hc₀ (ω : Ω) (t : Icc (0 : ℝ) d.T) : 0 ≤ c ω t :=
    mul_nonneg (sq_nonneg _) (hV₀ ω t)
  obtain ⟨Z,hZm,hZₐ,hEq⟩ :=
    exists_adapted_dissipativeLampertiFlow hT.le ℱc source c hsm hcm hsₐ hcₐ hc₀
      hDa hCa' hSign hL hB hLip hBound
  exact ⟨J,Z,hJm,hJM,hJI,hZm,hZₐ,hEq⟩

end DufetelleMath.MathematicalFinance
