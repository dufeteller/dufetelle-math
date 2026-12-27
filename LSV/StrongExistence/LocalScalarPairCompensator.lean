/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ScalarPairCommonStop
import LSV.LocalizedFiniteCrossCompensator

/-! The mixed bracket of two genuine local integrals against one Brownian
motion, on the same smaller stopping time. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.OriginalLSVCoefficientValues

theorem local_scalar_pair_compensator_at_common_stop
    (d : OriginalLSVCoefficientValues) (hT : 0 < d.T) [Fact (0 ≤ d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (W p q : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le μ ℱ W) (hWc : ∀ ξ, Continuous (W · ξ))
    (hp : IsStronglyProgressive ℱ p) (hq : IsStronglyProgressive ℱ q)
    (J K : Ω → C(Icc (0 : ℝ) d.T, ℝ))
    (hJ : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le p) J)
    (hK : d.IsContinuousLocalUnitClockItoIntegral hT.le μ ℱ W (d.progressiveRealExtension hT.le q) K)
    (σ ρ : ℕ → Ω → Icc (0 : ℝ) d.T)
    (hJσ : d.LocalBracketIntegralOnStops hT.le μ ℱ W (d.progressiveRealExtension hT.le p)
      (fun _ _ => 1) σ J)
    (hKρ : d.LocalBracketIntegralOnStops hT.le μ ℱ W (d.progressiveRealExtension hT.le q)
      (fun _ _ => 1) ρ K)
    (n : ℕ) (τ : Ω → Icc (0 : ℝ) d.T)
    (hσ : IsStoppingTime ℱ (fun ξ => (σ n ξ : WithTop (Icc (0 : ℝ) d.T))))
    (hρ : IsStoppingTime ℱ (fun ξ => (ρ n ξ : WithTop (Icc (0 : ℝ) d.T))))
    (hτ : IsStoppingTime ℱ (fun ξ => (τ ξ : WithTop (Icc (0 : ℝ) d.T))))
    (hτJ : ∀ ξ, τ ξ ≤ σ n ξ) (hτK : ∀ ξ, τ ξ ≤ ρ n ξ) :
    let a := d.stoppedBracketDensity (d.progressiveRealExtension hT.le p) τ
    let b := d.stoppedBracketDensity (d.progressiveRealExtension hT.le q) τ
    Integrable (fun w : Ω × ℝ => a w.2 w.1*b w.2 w.1) (μ.prod (volume.restrict (Ioc 0 d.T))) ∧
      Martingale (fun t ξ => J ξ (min t (τ ξ))*K ξ (min t (τ ξ)) -
        ∫ r in Ioc 0 t.val, a r ξ*b r ξ) ℱ μ := by
  intro a b
  let V := fun t ξ => W (min t (τ ξ)) ξ
  let θ := d.stoppedBracketDensity (fun _ _ => 1) τ
  let Js := fun t ξ => J ξ (min t (τ ξ))
  let Ks := fun t ξ => K ξ (min t (τ ξ))
  have hJs := hJ.finite_at_smaller_stop (hT := hT) hc hW hWc hp hJσ n hσ hτ hτJ
  have hKs := hK.finite_at_smaller_stop (hT := hT) hc hW hWc hq hKρ n hρ hτ hτK
  have hJM := hJσ.martingale_at_smaller_stop (hT := hT) n hτ hτJ
  have hKM := hKρ.martingale_at_smaller_stop (hT := hT) n hτ hτK
  obtain ⟨hVM,hV₂,hθi,hVQ⟩ := d.unitClock_stopped_driver_data hT μ ℱ W hW.martingale
    hW.square_martingale hW.memLp_two hWc τ hτ
  have hθm := d.stoppedBracketDensity_measurable (fun _ _ => 1) measurable_const τ
    (d.finite_stoppingTime_measurable ℱ τ hτ)
  have hθ₀ (r : ℝ) (ξ : Ω) : 0 ≤ θ r ξ := by
    by_cases h : r ≤ (τ ξ).val <;> simp [θ,stoppedBracketDensity,h]
  have hVc (ξ : Ω) : Continuous (V · ξ) := (hWc ξ).comp (continuous_id.min continuous_const)
  obtain ⟨hi,hcross⟩ := d.finiteBracketIntegrals_actual_cross_compensator hT μ ℱ V V θ θ θ
    hVM hVM hθm hθm hθm hθi hθi (ae_of_all _ (fun z => ⟨hθ₀ _ _,hθ₀ _ _,by rw [pow_two]⟩))
    hVQ hVQ (by simpa only [pow_two] using hVQ) hV₂ hV₂ hVc hVc p q Js Ks hp hq hJs hKs hJM hKM
  have hprod (r : ℝ) (ξ : Ω) :
      a r ξ*b r ξ = d.progressiveRealExtension hT.le p r ξ*d.progressiveRealExtension hT.le q r ξ*θ r ξ := by
    by_cases h : r ≤ (τ ξ).val <;> simp [a,b,θ,stoppedBracketDensity,h]
  simp only [hprod,Js,Ks]
  rw [hc] at hcross
  exact ⟨hi,hcross⟩

end LSV.OriginalLSVCoefficientValues
