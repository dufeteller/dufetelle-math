/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedBorelMarks
import DufetelleMath.MathematicalFinance.MarkedKernelPropagation

/-! Actual Borel fixing payoffs on inverse-weighted trace spaces. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The marked kernel identity gives analyticity of the actual price of
bounded Borel coupons on weighted L² traces. The only model-dependent
inputs are the initial and frozen forward pairings with the real law. -/
theorem analyticOnNhd_weighted_borelPathExpectation
    {S D Ω : Type*} [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    {ν : Measure S} (H : S → ℝ) (hH : MemLp (fun x => (H x)⁻¹) 2 ν)
    (region : Set D) (hRegion : IsOpen region)
    (P : ℕ → D → Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν) (initial : D → Lp ℝ 2 ν)
    (μ : D → Measure Ω) [∀ d, IsFiniteMeasure (μ d)] (F : D → Filtration ℕ mΩ)
    (X : D → ℕ → Ω → S) (hX : ∀ d i, Measurable[F d i] (X d i))
    (K : D → ℕ → Kernel S S) [∀ d i, IsMarkovKernel (K d i)]
    (hMarkov : ∀ d ∈ region, ∀ i (f : S → ℝ), Measurable f → (∃ B : ℝ, ∀ s, ‖f s‖ ≤ B) →
      (μ d)[f ∘ X d (i+1) | F d i] =ᵐ[μ d] fun ω => ∫ y, f y ∂K d i (X d i ω))
    (g : ℕ → S → ℝ) (hg : ∀ i, Measurable (g i)) (B : ℕ → ℝ≥0)
    (hgB : ∀ i y, ‖g i y‖ ≤ B i)
    (hinit : ∀ d ∈ region, ∀ f, Measurable f → (∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) →
      (∫ x, f x * (initial d x / H x) ∂ν) = ∫ x, f x ∂((μ d).map (X d 0)))
    (hP : ∀ d ∈ region, ∀ i (e : Lp ℝ 2 ν) (f : S → ℝ),
      Measurable f → (∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) →
      (∫ x, f x * (P i d e x / H x) ∂ν) =
        ∫ x, (∫ y, f y ∂K d i x) * (e x / H x) ∂ν)
    (n : ℕ) (hPa : ∀ i < n, AnalyticOnNhd ℝ (P i) region)
    (hIa : AnalyticOnNhd ℝ initial region) :
    AnalyticOnNhd ℝ (fun d => ∫ ω, ∏ i ∈ Finset.range n, g i (X d (i+1) ω) ∂μ d) region := by
  let observe (e : Lp ℝ 2 ν) (f : S → ℝ) := ∫ x, f x * (e x / H x) ∂ν
  let M (i : ℕ) : Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 ν :=
    lpMeasurableMark (g i) (hg i).aestronglyMeasurable (B i) (ae_of_all _ (hgB i))
  refine analyticOnNhd_markedPathExpectation region P M initial observe (weightedL2Mass H hH)
    (fun e => by simp [observe, weightedL2Mass_apply]) μ F X hX K hMarkov g hg
    (fun i => B i) (fun i => (B i).coe_nonneg) hgB hinit hP ?_ n hPa hIa hRegion
  intro i e f _ _
  apply integral_congr_ae
  filter_upwards [lpMeasurableMark_coe (g i) (hg i).aestronglyMeasurable (B i)
    (ae_of_all _ (hgB i)) e] with x hx
  change f x * (M i e x / H x) = (g i x * f x) * (e x / H x)
  rw [show M i e x = _ from hx]
  ring

end DufetelleMath.MathematicalFinance
