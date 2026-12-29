/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedGraphJetSolution

/-! The same constants work for every source in every member of the family. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι : Type*} {F₀ F₁ G₀ G₁ Y₀ Y₁ : ι → Type}
  [∀ i, NormedAddCommGroup (F₀ i)] [∀ i, NormedSpace ℝ (F₀ i)]
  [∀ i, NormedAddCommGroup (F₁ i)] [∀ i, NormedSpace ℝ (F₁ i)]
  [∀ i, NormedAddCommGroup (G₀ i)] [∀ i, NormedSpace ℝ (G₀ i)]
  [∀ i, NormedAddCommGroup (G₁ i)] [∀ i, NormedSpace ℝ (G₁ i)]
  [∀ i, NormedAddCommGroup (Y₀ i)] [∀ i, NormedSpace ℝ (Y₀ i)]
  [∀ i, NormedAddCommGroup (Y₁ i)] [∀ i, NormedSpace ℝ (Y₁ i)]

local notation "Sys[" i "]" => PairedGraphEquation (F₀ i) (F₁ i) (G₀ i) (G₁ i) (Y₀ i) (Y₁ i)
local notation "Paths[" i "]" => PairedGraphPaths (F₀ i) (F₁ i) (G₀ i) (G₁ i) (Y₀ i) (Y₁ i)

theorem HasPairedGraphJets.reindex {n : ℕ} {M : ∀ i, Paths[i]} (h : HasPairedGraphJets n M)
    {κ : Type*} (p : κ → ι) : HasPairedGraphJets n (fun j => M (p j)) :=
  ⟨h.1.reindex p,h.2.1.reindex p,h.2.2.1.reindex p,h.2.2.2.1.reindex p,h.2.2.2.2.reindex p⟩

variable [∀ i, CompleteSpace (G₀ i)] [∀ i, CompleteSpace (G₁ i)]
  {n : ℕ} (M : ∀ i, PairedGraphPaths (F₀ i) (F₁ i) (G₀ i) (G₁ i) (Y₀ i) (Y₁ i)) (P : ∀ i, PairedGraphEquation (F₀ i) (F₁ i) (G₀ i) (G₁ i) (Y₀ i) (Y₁ i))
  (Q : ∀ i, ℝ → F₀ i →L[ℝ] F₀ i) (R : ∀ i, ℝ → F₁ i →L[ℝ] F₁ i)
  (S : ∀ i, ℝ → G₀ i →L[ℝ] G₀ i) (T : ∀ i, ℝ → G₁ i →L[ℝ] G₁ i)
  (hs : ∀ i a b, S i (a+b) = (S i a).comp (S i b))
  (ht : ∀ i a b, T i (a+b) = (T i a).comp (T i b))
  (hm : ∀ i, (M i).Realizes (Q i) (R i) (S i) (T i) (P i))
  (hj : HasPairedGraphJets n M)
  {ρ : ∀ i, F₁ i → F₀ i} {m : ∀ i, G₀ i → G₁ i → Prop}
  {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
  (E : ∀ i, PairedGraphResolution (P i) a b (ρ i) (m i))

include hs ht hm hj ha hb in
theorem exists_pairedGraphJetEstimates {X : ι → Type} (data : ∀ i, X i → ℝ)
    (f : ∀ i, X i → F₀ i) (g : ∀ i, X i → F₁ i)
    (hd : ∀ i x, 0 ≤ data i x) (hρ : ∀ i x, ρ i (g i x) = f i x)
    (hf : ∀ i x, HasPhysicalOrbitBound (n+1) (fun t => Q i t (f i x)) (data i x))
    (hg : ∀ i x, HasPhysicalOrbitBound n (fun t => R i t (g i x)) (data i x)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i x,
      HasPhysicalOrbitBound (n+1) (fun t => S i t ((E i).solve (g i x)).1) (B * data i x) ∧
      HasPhysicalOrbitBound n (fun t => T i t ((E i).solve (g i x)).2) (B * data i x) := by
  let p := fun z : Σ i, X i => z.1
  let w := fun z : Σ i, X i => data z.1 z.2
  have h := hasScaledRealJets_pairedSolution
    (fun z => M (p z)) (fun z => P (p z)) (fun z => Q (p z)) (fun z => R (p z))
    (fun z => S (p z)) (fun z => T (p z)) (fun z => hs (p z)) (fun z => ht (p z))
    (fun z => hm (p z)) (hj.reindex p) (ρ := fun z => ρ (p z)) (m := fun z => m (p z))
    ha hb (fun z => E (p z)) w (fun z => f z.1 z.2) (fun z => g z.1 z.2)
    (fun z => hd z.1 z.2) (fun z => hρ z.1 z.2)
    ⟨fun z => (hf z.1 z.2).1,1,zero_le_one,fun z k hk =>
      ((hf z.1 z.2).2 k hk).trans_eq (one_mul _).symm⟩
    ⟨fun z => (hg z.1 z.2).1,1,zero_le_one,fun z k hk =>
      ((hg z.1 z.2).2 k hk).trans_eq (one_mul _).symm⟩
  obtain ⟨L,hL,hl⟩ := h.1.2
  obtain ⟨H,_,hh⟩ := h.2.2
  refine ⟨max L H,hL.trans (le_max_left _ _),fun i x =>
    ⟨⟨h.1.1 ⟨i,x⟩,fun k hk => (hl ⟨i,x⟩ k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hd i x))⟩,
     ⟨h.2.1 ⟨i,x⟩,fun k hk => (hh ⟨i,x⟩ k hk).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hd i x))⟩⟩⟩

end DufetelleMath.MathematicalFinance
