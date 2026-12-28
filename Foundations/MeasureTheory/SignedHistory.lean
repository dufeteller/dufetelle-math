/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.L2KernelFlow
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Signed observations of a pivot density on a finite history of the path. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
  {μ : Measure E} {Q : ι → Measure E} {P : Measure (ι → E)}
  {F : ι → ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {K : ι → ι → Kernel E E}

/-- A signed weight on the past, represented by a bounded measurable function
on a finite grid. No distinctness of the observation dates is required. -/
def IsBoundedHistory (s : ι) (W : (ι → E) → ℝ) : Prop :=
  ∃ (I : Finset ι) (g : (I → E) → ℝ) (M : ℝ), (∀ i ∈ I, i ≤ s) ∧
    Measurable g ∧ (∀ x, ‖g x‖ ≤ M) ∧ ∀ ω, W ω = g (I.restrict (π := fun _ => E) ω)

/-- Equality of every bounded Borel observation at the current date. -/
def RepresentsSignedHistory (P : Measure (ι → E)) (Q : ι → Measure E)
    (s : ι) (W : (ι → E) → ℝ) (v : Lp ℝ 2 μ) : Prop :=
  ∀ f : E → ℝ, Measurable f → ∀ B : ℝ, (∀ z, ‖f z‖ ≤ B) →
    (∫ ω, W ω * f (ω s) ∂P) = ∫ z, v z * f z ∂Q s

theorem isBoundedHistory_one (s : ι) : IsBoundedHistory (E := E) s (fun _ => 1) :=
  ⟨∅,fun _ => 1,1,by simp,measurable_const,fun _ => le_of_eq norm_one,fun _ => rfl⟩

omit [LinearOrder ι] in
theorem representsSignedHistory_one {a : ι} (ha : P.map (fun ω => ω a) = Q a)
    (hac : Q a ≪ μ) {e : Lp ℝ 2 μ} (he : ∀ᵐ z ∂μ, e z = 1) :
    RepresentsSignedHistory P Q a (fun _ => 1) e := by
  intro f hf _ _
  simp only [one_mul]
  have hi := integral_map (μ := P) (measurable_pi_apply a).aemeasurable hf.aestronglyMeasurable
  rw [ha] at hi
  refine hi.symm.trans (integral_congr_ae ?_)
  filter_upwards [he.filter_mono hac.ae_le] with z hz
  rw [hz,one_mul]

theorem IsBoundedHistory.mark {s t : ι} (hst : s ≤ t) {W : (ι → E) → ℝ}
    (h : IsBoundedHistory s W) {m : E → ℝ} (hm : Measurable m)
    {B : ℝ} (hb : ∀ z, ‖m z‖ ≤ B) :
    IsBoundedHistory t (fun ω => W ω * m (ω t)) := by
  obtain ⟨I,g,M,hI,hg,hM,he⟩ := h
  let J := insert t I
  have hsub : I ⊆ J := Finset.subset_insert t I
  let i : J := ⟨t,Finset.mem_insert_self t I⟩
  let p := Finset.restrict₂ (π := fun _ => E) hsub
  refine ⟨J,fun x => g (p x) * m (x i),M*B,?_,?_,?_,?_⟩
  · intro j hj
    exact (Finset.mem_insert.mp hj).elim Eq.le fun h' => (hI _ h').trans hst
  · exact (hg.comp (Finset.measurable_restrict₂ hsub)).mul (hm.comp (measurable_pi_apply i))
  · intro x
    rw [norm_mul]
    exact mul_le_mul (hM _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hM (p x)))
  intro ω
  exact congrArg (· * m (ω t)) (he ω)

omit [LinearOrder ι] in
theorem RepresentsSignedHistory.mark {s : ι} {W : (ι → E) → ℝ} {v : Lp ℝ 2 μ}
    (h : RepresentsSignedHistory P Q s W v) (hac : Q s ≪ μ)
    {m : E → ℝ} (hm : Measurable m) {M : ℝ} (hb : ∀ z, ‖m z‖ ≤ M)
    {w : Lp ℝ 2 μ} (hw : ∀ᵐ z ∂μ, w z = m z * v z) :
    RepresentsSignedHistory P Q s (fun ω => W ω * m (ω s)) w := by
  intro f hf B hB
  have h' := h _ (hm.mul hf) (M*B) fun z => by
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul (hb _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hb z))
  simp only [Pi.mul_apply] at h'
  simp_rw [mul_assoc]
  refine h'.trans (integral_congr_ae ?_)
  filter_upwards [hw.filter_mono hac.ae_le] with z hz
  rw [hz,mul_comm (m z) (v z),mul_assoc]

end DufetelleMath.MeasureTheory
