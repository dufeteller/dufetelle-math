/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AbsolutelyContinuousExp
import Foundations.MeasureTheory.ConditionalLaw
import Foundations.MeasureTheory.MeanSquare
import Foundations.Probability.SupermartingaleExpectation

/-!
# Reusing the mathematical foundations

The examples use individual modules for absolute continuity, mean-square
convergence, conditional expectation and martingales.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace LSV.Examples

/-- Exponentiation preserves absolute continuity on a compact interval. -/
example {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => Real.exp (f t)) a b :=
  DufetelleMath.Analysis.absolutelyContinuous_exp hf

/-- Mean-square approximation gives convergence in the (L^2) space. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 μ) (hY : MemLp Y 2 μ)
    (h : Tendsto (fun n => ∫ ω, ‖X n ω - Y ω‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hX n).toLp (X n)) atTop (𝓝 (hY.toLp Y)) :=
  (DufetelleMath.MeasureTheory.tendsto_toLp_two_iff_integral_norm_sub_sq hX hY).mpr h

/-- A conditional expectation identified under the law of an observable pair
also gives the conditional expectation on the original sample space. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Ω → ℝ × ℝ) (hZ : Measurable Z)
    (M : ℝ → ℝ) (hM : StronglyMeasurable M) (hV : Integrable Prod.snd (μ.map Z))
    (he : (M ∘ Prod.fst) =ᵐ[μ.map Z]
      (μ.map Z)[Prod.snd | MeasurableSpace.comap Prod.fst inferInstance]) :
    (M ∘ Prod.fst ∘ Z) =ᵐ[μ]
      μ[Prod.snd ∘ Z | MeasurableSpace.comap (Prod.fst ∘ Z) inferInstance] :=
  DufetelleMath.MeasureTheory.conditional_expectation_of_observable_law μ (μ.map Z) Z hZ rfl
    Prod.fst measurable_fst Prod.snd M hM hV he

/-- A supermartingale with expectations all equal to the same constant
satisfies the martingale identity. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω)) (X : ℕ → Ω → ℝ)
    (hX : Supermartingale X ℱ μ) (c : ℝ) (hc : ∀ t, (∫ ω, X t ω ∂μ) = c) :
    Martingale X ℱ μ :=
  DufetelleMath.Probability.supermartingale_martingale_of_constant_expectation μ ℱ X hX
    (fun s t _ => (hc t).trans (hc s).symm)

end LSV.Examples
