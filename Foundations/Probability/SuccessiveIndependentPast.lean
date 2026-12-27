/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Process.Filtration

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
set_option autoImplicit false
namespace LSV

/-- An adapted finite sequence is independent if each variable after the
first is independent of the sigma-algebra containing all preceding ones. -/
theorem iIndepFun_of_successive_independent_past_general {Ω ι E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (n : ℕ) (τ : Fin (n+1) → ι) (hτ : Monotone τ)
    (X : Fin (n+1) → Ω → E) (hX : ∀ i,Measurable[ℱ (τ i)] (X i))
    (hind : ∀ i : Fin n,Indep (ℱ (τ i.castSucc))
      (MeasurableSpace.comap (X i.succ) (inferInstance : MeasurableSpace E)) μ) :
    iIndepFun X μ := by
  apply (iIndepFun_iff _ _ μ).mpr
  intro S
  induction S using Finset.induction_on_max with
  | empty => intro f hf; simp
  | @insert a S ha ih =>
    intro f hf
    have haS : a∉S := by intro hh; exact (ha a hh).false
    have hS (i) (hi : i∈S) := hf i (Finset.mem_insert_of_mem hi)
    obtain rfl | ha0 := eq_or_ne a 0
    · have hSE : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun i hi => (not_lt_of_ge (Fin.zero_le i)) (ha i hi))
      simp [hSE]
    · let j : Fin n := a.pred ha0
      have hja : j.succ=a := Fin.succ_pred a ha0
      have hA : MeasurableSet[ℱ (τ j.castSucc)] (⋂ i∈S,f i) := by
        apply MeasurableSet.biInter (s := (S:Set (Fin (n+1)))) S.countable_toSet
        intro i hi
        have hij : i≤j.castSucc := by
          have hh := ha i hi
          rw [← hja] at hh
          exact Fin.le_castSucc_iff.mpr hh
        exact ((hX i).mono (ℱ.mono (hτ hij)) le_rfl).comap_le _ (hS i hi)
      have he := (Indep_iff _ _ μ).mp (hind j)
        (⋂ i∈S,f i) (f a) hA (by rw [hja]; exact hf a (Finset.mem_insert_self a S))
      rw [Finset.set_biInter_insert,Finset.prod_insert haS]
      rw [inter_comm,he,ih hS,mul_comm]

end LSV
