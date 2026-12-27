/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.ExponentialPriceDifference
import LSV.StrongExistence.StoppedPriceContraction

/-! Passage from the localized bracket bounds to equality of the two paths. -/

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve

variable {d : OriginalLSVCoefficientValues} {hT : 0 < d.T} {lam : ℝ} {hlam : 0 ≤ lam}
  {μ₀ : ProbabilityMeasure (ℝ × ℝ)} {C : d.WholeSpaceDensityCurve hT lam hlam μ₀}

/-- The diagonal conclusion for two solutions of the same factor-first
law, once the common factor and the localized bound (15.11) are available.
The spatial localization can also include exit from the factor interval. -/
theorem HasExponentialFactorFirstEquations.ae_eq_of_price_bracket_budget
    [Fact (0 ≤ d.T)] {Ω : Type*} [MeasurableSpace Ω]
    (H : WholeSpaceGeneratorFluxes C) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0 : ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (hc : relativeCompletedFiltration μ ℱ = ℱ) (X Y : Ω → VectorPath d.T)
    (hXa : StronglyAdapted ℱ (fun t ω => X ω t)) (hYa : StronglyAdapted ℱ (fun t ω => Y ω t))
    (B U : Icc (0 : ℝ) d.T → Ω → ℝ)
    (hB : FiniteHorizonBrownian d.T hT.le μ ℱ B) (hU : FiniteHorizonBrownian d.T hT.le μ ℱ U)
    (hBc : ∀ ω, Continuous (B · ω)) (hUc : ∀ ω, Continuous (U · ω))
    (hBU : Martingale (fun t ω => B t ω * U t ω) ℱ μ)
    (hX : C.HasExponentialFactorFirstEquations μ ℱ X B U)
    (hY : C.HasExponentialFactorFirstEquations μ ℱ Y B U)
    (hinit : ∀ᵐ ω ∂μ, X ω ⟨0, le_rfl, hT.le⟩ = Y ω ⟨0, le_rfl, hT.le⟩)
    (hfactor : ∀ᵐ ω ∂μ, ∀ t, (X ω t).2 = (Y ω t).2)
    (χ : ℕ → Ω → Icc (0 : ℝ) d.T)
    (hχ : ∀ n, IsStoppingTime ℱ (fun ω => (χ n ω : WithTop (Icc (0 : ℝ) d.T))))
    (hχm : ∀ᵐ ω ∂μ, Monotone (χ · ω))
    (hχe : ∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (χ n ω).val = d.T)
    (hχX : ∀ n ω, χ n ω ≤ planarPathExit d.T hT.le (n + 1 : ℝ) (X ω))
    (hχY : ∀ n ω, χ n ω ≤ planarPathExit d.T hT.le (n + 1 : ℝ) (Y ω))
    (hbudget :
      let κ := fun (t : Icc (0 : ℝ) d.T) (z : ℝ × ℝ) =>
        Real.exp z.1 * Real.sqrt (d.wholeSpaceEffectiveVariance C.density (t.val, z))
      let a := fun (t : Icc (0 : ℝ) d.T) z => κ t z * d.rho (t.val, z)
      let b := fun (t : Icc (0 : ℝ) d.T) z => κ t z * Real.sqrt (1 - (d.rho (t.val, z))^2)
      ∀ (n : ℕ) (s t : Icc (0 : ℝ) d.T), 0 < s.val → s ≤ t → ∃ G : Ω × ℝ → ℝ,
        Integrable G (μ.prod (volume.restrict (Ioc s.val t.val))) ∧
          ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc s.val t.val)),
            0 ≤ G w ∧ (w.2 ≤ (χ n w.1).val →
              let u := scalarTimeClamp d.T hT.le w.2
              (a u (X w.1 u) - a u (Y w.1 u))^2 + (b u (X w.1 u) - b u (Y w.1 u))^2 ≤
                |Real.exp (X w.1 u).1 - Real.exp (Y w.1 u).1| * G w)) :
    X =ᵐ[μ] Y := by
  obtain ⟨τ, hτ, -, hτend, hle, hQ⟩ := hX.exists_stopped_price_difference H μ ℱ hc X Y hXa hYa
    B U hB hU hBc hUc hBU hY hinit χ hχ hχm hχe
  have hz (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t,
      Real.exp (X ω (min t (τ n ω))).1 - Real.exp (Y ω (min t (τ n ω))).1 = 0 := by
    obtain ⟨hqm, hqi, hM, hMQ⟩ := hQ n
    refine d.stopped_price_difference_ae_eq_zero hT.le μ ℱ _ _ hM hMQ hqm hqi ?_
      (2 * Real.exp (n + 1 : ℝ)) (by positivity) ?_ ?_ ?_
    · intro ω
      exact (((Real.continuous_exp.comp continuous_fst).comp (X ω).continuous).sub
        ((Real.continuous_exp.comp continuous_fst).comp (Y ω).continuous)).comp
        (continuous_id.min continuous_const)
    · filter_upwards [hinit] with ω hi t
      exact stopped_exponential_difference_bounded hT.le _ (X ω) (Y ω) hi (τ n ω)
        ((hle n ω).trans (hχX n ω)) ((hle n ω).trans (hχY n ω)) t
    · filter_upwards [hinit] with ω hi
      rw [min_eq_left (show (⟨0, le_rfl, hT.le⟩ : Icc (0 : ℝ) d.T) ≤ τ n ω from (τ n ω).property.1), hi, sub_self]
    · intro s t hs hst
      obtain ⟨G, hGi, hG⟩ := hbudget n s t hs hst
      refine ⟨G, hGi, ?_⟩
      have hr : ∀ᵐ w : Ω × ℝ ∂μ.prod (volume.restrict (Ioc s.val t.val)), w.2 ∈ Ioc s.val t.val :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hr, hG] with w hw ⟨hG₀, hGb⟩
      let u := scalarTimeClamp d.T hT.le w.2
      have huv : u.val = w.2 := scalarTimeClamp_value d.T hT.le w.2
        ⟨s.property.1.trans hw.1.le, hw.2.trans t.property.2⟩
      by_cases halive : w.2 ∈ Iic (τ n w.1).val
      · have hmin : min u (τ n w.1) = u := by
          apply min_eq_left
          change u.val ≤ (τ n w.1).val
          rwa [huv]
        have hcap : w.2 ≤ (χ n w.1).val := (show w.2 ≤ (τ n w.1).val from halive).trans (hle n w.1)
        refine ⟨indicator_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) _, ?_, hG₀⟩
        rw [show min (scalarTimeClamp d.T hT.le w.2) (τ n w.1) = scalarTimeClamp d.T hT.le w.2 from hmin]
        simpa only [stoppedBracketDensity, indicator_of_mem halive] using hGb hcap
      · simp only [stoppedBracketDensity, indicator_of_notMem halive]
        exact ⟨le_rfl, mul_nonneg (abs_nonneg _) hG₀, hG₀⟩
  filter_upwards [ae_all_iff.2 hz, hτend, hfactor] with ω hω hωend hωfactor
  obtain ⟨N, hN⟩ := hωend
  apply ContinuousMap.ext
  intro t
  have ht : t ≤ τ N ω := by change t.val ≤ (τ N ω).val; rw [hN N le_rfl]; exact t.property.2
  have he := hω N t
  rw [min_eq_left ht] at he
  exact Prod.ext (Real.exp_injective (sub_eq_zero.mp he)) (hωfactor t)

end LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve
