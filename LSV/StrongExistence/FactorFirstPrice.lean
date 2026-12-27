/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.FactorFirstStoppedPrice

/-! Reconstruction of the factor-first log-price integral on the original law. -/

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false

namespace LSV.OriginalLSVCoefficientValues

/-- Split the existing local log-price integral on its own stopping sequence
and glue the two actual continuous local integrals on the full horizon. -/
theorem exists_factor_first_price_integrals
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hcomplete : relativeCompletedFiltration μ ℱ = ℱ)
    (W B U k ρ : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B)
    (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hWc : ∀ ω, Continuous (W · ω)) (hBc : ∀ ω, Continuous (B · ω))
    (hUc : ∀ ω, Continuous (U · ω)) (hk : IsStronglyProgressive ℱ k)
    (hρ : IsStronglyProgressive ℱ ρ) (hr : ∀ t ω, |ρ t ω| ≤ 1)
    (hWB : Martingale (fun t ω => W t ω * B t ω -
      d.bracketDensityPrimitive (d.progressiveRealExtension hT.le ρ) t ω) ℱ μ)
    (hWU : Martingale (fun t ω => W t ω * U t ω - d.bracketDensityPrimitive
      (d.progressiveRealExtension hT.le (fun t ω => Real.sqrt (1 - (ρ t ω)^2))) t ω) ℱ μ)
    (hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ)
    (I : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hI : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W
      (d.progressiveRealExtension hT.le k) I) :
    ∃ J K : Ω → C(Icc (0 : ℝ) d.T, ℝ),
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ B
        (d.progressiveRealExtension hT.le (fun t ω => k t ω * ρ t ω)) J ∧
      d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ U
        (d.progressiveRealExtension hT.le (fun t ω => k t ω * Real.sqrt (1 - (ρ t ω)^2))) K ∧
      ∀ᵐ ω ∂μ, ∀ t, I ω t = J ω t + K ω t := by
  obtain ⟨σ, hσ, hmono, hend, hIs⟩ := hI
  let v := fun t ω => k t ω * ρ t ω
  let z := fun t ω => k t ω * Real.sqrt (1 - (ρ t ω)^2)
  have hv : IsStronglyProgressive ℱ v := fun t => (hk t).mul (hρ t)
  have hz : IsStronglyProgressive ℱ z := by
    intro t
    have hm : Measurable (fun x : ℝ => Real.sqrt (1 - x^2)) := by fun_prop
    exact (hk t).mul (hm.comp (hρ t).measurable).stronglyMeasurable
  let Is (n : ℕ) (ω : Ω) : C(Icc (0 : ℝ) d.T, ℝ) :=
    ⟨fun t => I ω (min t (σ n ω)), (I ω).continuous.comp (continuous_id.min continuous_const)⟩
  have hex (n : ℕ) : ∃ J K : Ω → C(Icc (0 : ℝ) d.T, ℝ),
      d.LocalizedBracketIntegralPiece hT.le μ ℱ B (d.progressiveRealExtension hT.le v)
        (fun _ _ => 1) (σ n) J ∧
      d.LocalizedBracketIntegralPiece hT.le μ ℱ U (d.progressiveRealExtension hT.le z)
        (fun _ _ => 1) (σ n) K ∧
      ∀ᵐ ω ∂μ, ∀ t, Is n ω t = J ω t + K ω t := by
    obtain ⟨hWM, hW2, hθi, hWQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ W hW.martingale
      hW.square_martingale hW.memLp_two hWc (σ n) (hσ n)
    have hIm : Measurable (Is n) := by
      apply ContinuousMap.measurable_iff_eval.2
      intro t
      exact (((hIs.integral_martingale n).stronglyAdapted t).mono (ℱ.le t)).measurable
    have hp : d.LocalizedBracketIntegralPiece hT.le μ ℱ W (d.progressiveRealExtension hT.le k)
        (fun _ _ => 1) (σ n) (Is n) :=
      ⟨hWM, hW2, hθi, hWQ, hIm, hIs.integral_martingale n, hIs.integral_property n,
        hIs.integral_compensator n⟩
    exact d.factor_first_stopped_price hT μ ℱ hcomplete W B U k ρ hW hB hU hWc hBc hUc
      hk hρ hr hWB hWU hBU _ (hσ n) _ hp
  choose Jn Kn hJn hKn he using hex
  obtain ⟨J, hJ, hJe⟩ := d.prepared_integral_pieces_glue hT μ ℱ hcomplete B v (fun _ _ => 1)
    hBc hv measurable_const (fun _ _ => zero_le_one) σ hσ hmono hend Jn hJn
  obtain ⟨K, hK, hKe⟩ := d.prepared_integral_pieces_glue hT μ ℱ hcomplete U z (fun _ _ => 1)
    hUc hz measurable_const (fun _ _ => zero_le_one) σ hσ hmono hend Kn hKn
  refine ⟨J, K, ⟨σ, hσ, hmono, hend, hJ⟩, ⟨σ, hσ, hmono, hend, hK⟩, ?_⟩
  filter_upwards [ae_all_iff.2 he, hJe, hKe, hend] with ω hi hj hk hω
  obtain ⟨N, hN⟩ := hω
  intro t
  have ht : t ≤ σ N ω := by
    change t.val ≤ (σ N ω).val
    rw [hN N le_rfl]
    exact t.property.2
  have heq := hi N t
  change I ω (min t (σ N ω)) = Jn N ω t + Kn N ω t at heq
  rw [← hj N t, ← hk N t, min_eq_left ht] at heq
  exact heq

end LSV.OriginalLSVCoefficientValues
