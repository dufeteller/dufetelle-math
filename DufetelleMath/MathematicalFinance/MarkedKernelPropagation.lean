/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.MarkovMarkedPayoff
import Foundations.Analysis.AnalyticMarkedPropagation

/-! Identification of the analytic marked propagator by its Markov kernel pairing. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.Probability

variable {S D E : Type*} [MeasurableSpace S]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup D] [NormedSpace ℝ D] in
/-- When the forward operators and marks have the expected pairing with
bounded measurable tests, the analytic marked propagation implements
exactly the Markov kernel recursion. -/
theorem markedLinearPropagation_pairing_eq_markedKernelIntegral
    (P : ℕ → D → E →L[ℝ] E) (M : ℕ → E →L[ℝ] E) (d : D)
    (initial : E) (μ₀ : Measure S) (observe : E → (S → ℝ) → ℝ)
    (K : ℕ → Kernel S S) [∀ n, IsMarkovKernel (K n)]
    (g : ℕ → S → ℝ) (hg : ∀ i, Measurable (g i))
    (hB : ∀ i, ∃ B : ℝ, ∀ y, ‖g i y‖ ≤ B)
    (hinit : ∀ f, Measurable f → (∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) → observe initial f = ∫ x, f x ∂μ₀)
    (hP : ∀ i e f, Measurable f → (∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) →
      observe (P i d e) f = observe e (fun x => ∫ y, f y ∂K i x))
    (hM : ∀ i e f, Measurable f → (∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) →
      observe (M i e) f = observe e (fun y => g i y * f y))
    (n : ℕ) (f : S → ℝ) (hf : Measurable f) (hfB : ∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) :
    observe (markedLinearPropagation ((List.range n).map (fun i => (P i, M i))) d initial) f =
      markedKernelIntegral K g μ₀ n f := by
  induction n generalizing f with
  | zero => exact hinit f hf hfB
  | succ n ih =>
    let v := fun y => g n y * f y
    have hv : Measurable v := (hg n).mul hf
    obtain ⟨B,hB⟩ := hB n
    obtain ⟨C,hC⟩ := hfB
    have hvB (y : S) : ‖v y‖ ≤ max 0 B * max 0 C := by
      rw [show v y = g n y * f y from rfl,norm_mul]
      exact mul_le_mul ((hB y).trans (le_max_right _ _)) ((hC y).trans (le_max_right _ _))
        (norm_nonneg _) (le_max_left _ _)
    simp only [List.range_succ,List.map_append,List.map_singleton,markedLinearPropagation,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [hM n _ f hf ⟨C,hC⟩, hP n _ v hv ⟨_,hvB⟩]
    exact ih _ (hv.stronglyMeasurable.integral_kernel (κ := K n)).measurable
      ⟨_,norm_kernelIntegral_le_of_bound (K n) v hv hvB⟩

/-- For a family of Markov laws identified by the forward-kernel pairing,
the actual expectation of the product of the observations is analytic. -/
theorem analyticOnNhd_markedPathExpectation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (region : Set D) (P : ℕ → D → E →L[ℝ] E) (M : ℕ → E →L[ℝ] E)
    (initial : D → E) (observe : E → (S → ℝ) → ℝ) (mass : E →L[ℝ] ℝ)
    (hMass : ∀ e, mass e = observe e (fun _ => 1))
    (μ : D → Measure Ω) [∀ d, IsFiniteMeasure (μ d)] (F : D → Filtration ℕ mΩ)
    (X : D → ℕ → Ω → S) (hX : ∀ d i, Measurable[F d i] (X d i))
    (K : D → ℕ → Kernel S S) [∀ d i, IsMarkovKernel (K d i)]
    (hMarkov : ∀ d ∈ region, ∀ i (f : S → ℝ), Measurable f → (∃ B : ℝ, ∀ s, ‖f s‖ ≤ B) →
      (μ d)[f ∘ X d (i+1) | F d i] =ᵐ[μ d] fun ω => ∫ y, f y ∂K d i (X d i ω))
    (g : ℕ → S → ℝ) (hg : ∀ i, Measurable (g i))
    (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i) (hgB : ∀ i y, ‖g i y‖ ≤ B i)
    (hinit : ∀ d ∈ region, ∀ f, Measurable f → (∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) →
      observe (initial d) f = ∫ x, f x ∂((μ d).map (X d 0)))
    (hP : ∀ d ∈ region, ∀ i e f, Measurable f → (∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) →
      observe (P i d e) f = observe e (fun x => ∫ y, f y ∂K d i x))
    (hM : ∀ i e f, Measurable f → (∃ B : ℝ, ∀ y, ‖f y‖ ≤ B) →
      observe (M i e) f = observe e (fun y => g i y * f y))
    (n : ℕ) (hPa : ∀ i < n, AnalyticOnNhd ℝ (P i) region)
    (hIa : AnalyticOnNhd ℝ initial region)
    (hRegion : IsOpen region) :
    AnalyticOnNhd ℝ (fun d => ∫ ω, ∏ i ∈ Finset.range n, g i (X d (i+1) ω) ∂μ d) region := by
  let steps := (List.range n).map (fun i => (P i, M i))
  have ha := analyticOnNhd_markedLinearPropagation steps region
    (fun p hp => by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
      exact hPa i (List.mem_range.mp hi)) hIa mass
  apply AnalyticOnNhd.congr hRegion ha
  intro d hd
  have hkernel := integral_mark_product_eq_markedKernelIntegral (F d) (X d) (hX d) (K d)
    (hMarkov d hd) g hg B hB hgB n (fun _ => 1) measurable_const zero_le_one
      (fun _ => norm_one.le)
  have hstate := markedLinearPropagation_pairing_eq_markedKernelIntegral P M d (initial d)
    ((μ d).map (X d 0)) observe (K d) g hg (fun i => ⟨B i,hgB i⟩) (hinit d hd) (hP d hd) hM n
      (fun _ => 1) measurable_const ⟨1,fun _ => norm_one.le⟩
  change mass (markedLinearPropagation steps d (initial d)) = _
  rw [hMass]
  exact hstate.trans (by simpa only [mul_one] using hkernel.symm)

end DufetelleMath.MathematicalFinance
