/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! A finite-grid barrier estimate using the drift only on paths below the barrier. -/

open MeasureTheory Set Filter

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

/-- On each grid the first crossing of one half contributes at least one half
to the stopped expectation. Drift control is needed only before that crossing. -/
theorem gridBarrier {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} (hT : 0 ≤ T) (F : Icc (0 : ℝ) T → Ω → ℝ)
    (hm : ∀ t, Measurable (F t)) (hi : ∀ t, Integrable (F t) P)
    (hn : ∀ t, 0 ≤ᵐ[P] F t) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ (I : Finset (Icc (0 : ℝ) T)) (s t : Icc (0 : ℝ) T),
      (∀ i ∈ I, i ≤ s) → s ≤ t →
      (∫ ω in {ω | ∀ i ∈ I, F i ω ≤ 1/2}, F t ω ∂P) -
        (∫ ω in {ω | ∀ i ∈ I, F i ω ≤ 1/2}, F s ω ∂P) ≤ b*(t.val-s.val)) :
    ∀ I : Finset (Icc (0 : ℝ) T), P.real {ω | ∃ i ∈ I, 1/2 < F i ω} ≤
      2*((∫ ω, F ⟨0, le_rfl, hT⟩ ω ∂P) + b*T) := by
  let start : Icc (0 : ℝ) T := ⟨0, le_rfl, hT⟩
  let A (J : Finset (Icc (0 : ℝ) T)) := {ω | ∀ i ∈ J, F i ω ≤ 1/2}
  have hA (J : Finset (Icc (0 : ℝ) T)) : MeasurableSet (A J) := by
    rw [show A J = ⋂ i ∈ J, {ω | F i ω ≤ 1/2} by
      ext ω
      simp only [A, mem_iInter, mem_ofPred_eq]]
    exact J.measurableSet_biInter fun i _ => measurableSet_le (hm i) measurable_const
  intro I
  have inv : ∃ s : Icc (0 : ℝ) T, (s = start ∨ s ∈ I) ∧ (∀ i ∈ I, i ≤ s) ∧
      (1-P.real (A I))/2 + (∫ ω in A I, F s ω ∂P) ≤
        (∫ ω, F start ω ∂P) + b*s.val := by
    induction I using Finset.induction_on_max with
    | empty =>
      refine ⟨start, Or.inl rfl, by simp, ?_⟩
      simp [start, A]
    | insert t J hJ ih =>
      obtain ⟨s, hs, hl, hu⟩ := ih
      have hst : s ≤ t := hs.elim (fun e => e.symm ▸ (show start ≤ t from t.prop.1))
        (fun hs' => (hJ s hs').le)
      refine ⟨t, Or.inr (Finset.mem_insert_self _ _), ?_, ?_⟩
      · intro i hi'
        exact (Finset.mem_insert.mp hi').elim Eq.le fun hj => (hJ i hj).le
      have hsub : A (insert t J) ⊆ A J := fun _ hω i hj =>
        hω i (Finset.mem_insert_of_mem hj)
      have hd : (∫ _ in A J \ A (insert t J), (1/2 : ℝ) ∂P) ≤
          ∫ ω in A J \ A (insert t J), F t ω ∂P := by
        refine setIntegral_mono_on (integrable_const _).integrableOn (hi t).integrableOn
          ((hA J).diff (hA _)) ?_
        intro ω hω
        apply le_of_not_ge
        intro ht
        exact hω.2 (fun i hi' => (Finset.mem_insert.mp hi').elim
          (fun e => e.symm ▸ ht) (hω.1 i))
      rw [setIntegral_const, smul_eq_mul, measureReal_sdiff hsub (hA _),
        setIntegral_sdiff (hA _) (hi t).integrableOn hsub] at hd
      have hg : (∫ ω in A J, F t ω ∂P) - (∫ ω in A J, F s ω ∂P) ≤
          b*(t.val-s.val) := h J s t hl hst
      linarith only [hu, hd, hg]
  obtain ⟨s, -, -, hu⟩ := inv
  have he : {ω | ∃ i ∈ I, 1/2 < F i ω} = (A I)ᶜ := by
    ext ω
    simp only [A, mem_compl_iff, mem_ofPred_eq, not_forall, not_le, exists_prop]
  rw [he, probReal_compl_eq_one_sub (hA I)]
  change 1 - P.real (A I) ≤ 2*((∫ ω, F start ω ∂P) + b*T)
  linarith only [hu, setIntegral_nonneg_of_ae (s := A I) (hn s),
    mul_le_mul_of_nonneg_left s.prop.2 hb]

end DufetelleMath.MeasureTheory
