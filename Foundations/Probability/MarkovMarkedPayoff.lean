/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Marked states of a finite observation calendar and actual Markov expectations. -/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory BigOperators

namespace DufetelleMath.Probability

variable {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]

/-- Backward integration of a terminal test against a finite sequence of
Markov kernels, multiplying by the mark at each observation. -/
noncomputable def markedKernelIntegral (K : ℕ → Kernel S S) (g : ℕ → S → ℝ)
    (initial : Measure S) : ℕ → (S → ℝ) → ℝ
  | 0, f => ∫ x, f x ∂initial
  | n + 1, f => markedKernelIntegral K g initial n (fun x => ∫ y, g n y * f y ∂K n x)

/-- A Markov kernel preserves a uniform bound on the norm of an integrand. -/
theorem norm_kernelIntegral_le_of_bound (K : Kernel S S) [IsMarkovKernel K]
    (f : S → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (x : S) :
    ‖∫ y, f y ∂K x‖ ≤ B := by
  have hi : Integrable f (K x) := Integrable.of_bound hf.aestronglyMeasurable _ (ae_of_all _ hB)
  calc
    _ ≤ ∫ y, ‖f y‖ ∂K x := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : S, B ∂K x := integral_mono hi.norm (integrable_const _) hB
    _ = B := by simp only [integral_const,probReal_univ,one_smul]

private theorem integral_mul_eq_integral_mul_condExp {μ : Measure Ω} [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f w : Ω → ℝ}
    (hw : StronglyMeasurable[m] w) (hf : Integrable f μ) (hwf : Integrable (w * f) μ) :
    (∫ x, w x * f x ∂μ) = ∫ x, w x * (μ[f | m]) x ∂μ := by
  have he := condExp_mul_of_stronglyMeasurable_left hw hwf hf
  exact (integral_condExp (f := w * f) hm).symm.trans (integral_congr_ae he)

/-- The expected product of marks of an adapted process with the given
Markov transitions equals the finite kernel recursion. This includes
real signed marks and any bounded measurable terminal test. -/
theorem integral_mark_product_eq_markedKernelIntegral {μ : Measure Ω} [IsFiniteMeasure μ]
    (F : Filtration ℕ mΩ) (X : ℕ → Ω → S)
    (hX : ∀ i, Measurable[F i] (X i))
    (K : ℕ → Kernel S S) [∀ i, IsMarkovKernel (K i)]
    (hM : ∀ i (f : S → ℝ), Measurable f → (∃ B : ℝ, ∀ s, ‖f s‖ ≤ B) →
      μ[f ∘ X (i+1) | F i] =ᵐ[μ] fun ω => ∫ y, f y ∂K i (X i ω))
    (g : ℕ → S → ℝ) (hg : ∀ i, Measurable (g i))
    (B : ℕ → ℝ) (hB : ∀ i, 0 ≤ B i) (hgB : ∀ i y, ‖g i y‖ ≤ B i)
    (n : ℕ) (f : S → ℝ) (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ y, ‖f y‖ ≤ C) :
    (∫ ω, (∏ i ∈ Finset.range n, g i (X (i+1) ω)) * f (X n ω) ∂μ) =
      markedKernelIntegral K g (μ.map (X 0)) n f := by
  induction n generalizing f C with
  | zero =>
    simp only [Finset.range_zero,Finset.prod_empty,one_mul,markedKernelIntegral]
    exact (integral_map (hX 0 |>.mono (F.le 0) le_rfl).aemeasurable hf.aestronglyMeasurable).symm
  | succ n ih =>
    let w := fun ω => ∏ i ∈ Finset.range n, g i (X (i+1) ω)
    let v := fun y => g n y * f y
    let u := fun x => ∫ y, v y ∂K n x
    have hw : StronglyMeasurable[F n] w := by
      apply Measurable.stronglyMeasurable
      exact Finset.measurable_prod _ fun i hi => (hg i).comp
        ((hX (i+1)).mono (F.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) le_rfl)
    have hwB (ω : Ω) : ‖w ω‖ ≤ ∏ i ∈ Finset.range n, B i := by
      rw [show w ω = ∏ i ∈ Finset.range n, g i (X (i+1) ω) from rfl, norm_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hgB i _)
    have hv : Measurable v := (hg n).mul hf
    have hvB (y : S) : ‖v y‖ ≤ B n * C := by
      rw [show v y = g n y * f y from rfl, norm_mul]
      exact mul_le_mul (hgB n y) (hfC y) (norm_nonneg _) (hB n)
    have hu : Measurable u := (hv.stronglyMeasurable.integral_kernel (κ := K n)).measurable
    have huB := norm_kernelIntegral_le_of_bound (K n) v hv hvB
    have hvX : Measurable (v ∘ X (n+1)) := hv.comp ((hX (n+1)).mono (F.le (n+1)) le_rfl)
    have hi : Integrable (v ∘ X (n+1)) μ :=
      Integrable.of_bound hvX.aestronglyMeasurable _ (ae_of_all _ (fun ω => hvB (X (n+1) ω)))
    have hwi : Integrable (w * (v ∘ X (n+1))) μ := by
      refine Integrable.of_bound (((hw.mono (F.le n)).measurable).mul hvX).aestronglyMeasurable
        ((∏ i ∈ Finset.range n, B i) * (B n * C)) (ae_of_all _ fun ω => ?_)
      rw [Pi.mul_apply,norm_mul]
      exact mul_le_mul (hwB ω) (hvB _) (norm_nonneg _) (Finset.prod_nonneg fun i _ => hB i)
    calc
      _ = ∫ ω, w ω * v (X (n+1) ω) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with ω
        simp only [w,v,Finset.prod_range_succ,mul_assoc]
      _ = ∫ ω, w ω * (μ[(v ∘ X (n+1)) | F n]) ω ∂μ :=
        integral_mul_eq_integral_mul_condExp (F.le n) hw hi hwi
      _ = ∫ ω, w ω * u (X n ω) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hM n v hv ⟨_,hvB⟩] with ω hω
        rw [hω]
      _ = markedKernelIntegral K g (μ.map (X 0)) n u := ih u hu (mul_nonneg (hB n) hC) huB
      _ = _ := rfl

end DufetelleMath.Probability
