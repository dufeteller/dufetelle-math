/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedGraphPaths

/-! Differentiate the coupled system by first resolving the light orbit and then using it in the heavy source. -/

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
theorem hasScaledRealJets_pairedSolution
    (d : ι → ℝ) (f : ∀ i, F₀ i) (g : ∀ i, F₁ i)
    (hd : ∀ i, 0 ≤ d i) (hρ : ∀ i, ρ i (g i) = f i)
    (hf : HasScaledRealJets (n+1) d (fun i t => Q i t (f i)))
    (hg : HasScaledRealJets n d (fun i t => R i t (g i))) :
    HasScaledRealJets (n+1) d (fun i t => S i t ((E i).solve (g i)).1) ∧
    HasScaledRealJets n d (fun i t => T i t ((E i).solve (g i)).2) := by
  let u := fun i => ((E i).solve (g i)).1
  let v := fun i => ((E i).solve (g i)).2
  have he (i : ι) := (hm i).2.2 (f i) (g i) (u i) (v i)
    ((E i).light _ _ (hρ i)) ((E i).heavy (g i))
  have hl (i : ι) : ((M i).light 0).IsInvertible := (hm i).1.symm ▸ (E i).invLight
  have hr (i : ι) : ((M i).heavy 0).IsInvertible := (hm i).2.1.symm ▸ (E i).invHeavy
  have hl' (i : ι) (x : G₀ i) : ‖x‖ ≤ a * ‖(M i).light 0 x‖ := by
    rw [(hm i).1]
    exact (E i).boundLight x
  have hr' (i : ι) (x : G₁ i) : ‖x‖ ≤ b * ‖(M i).heavy 0 x‖ := by
    rw [(hm i).2.1]
    exact (E i).boundHeavy x
  have hu := hasScaledRealJets_solution S u hs (fun i => (M i).light)
    (fun i t => (M i).raw t (Q i t (f i))) hj.1
    (HasUniformRealJets.apply hj.2.2.1 hf) hd (fun i t => (he i t).1) hl ha hl'
  have hg' := (HasUniformRealJets.apply hj.2.2.2.1 hg).add
    (HasUniformRealJets.apply hj.2.2.2.2 (hu.of_le (Nat.le_succ n)))
  exact ⟨hu,hasScaledRealJets_solution T v ht (fun i => (M i).heavy)
    (fun i t => (M i).flux t (R i t (g i)) + (M i).rank t (S i t (u i)))
    hj.2.1 hg' hd (fun i t => (he i t).2) hr hb hr'⟩

end DufetelleMath.MathematicalFinance
