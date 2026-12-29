/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LinearRelations
import DufetelleMath.MathematicalFinance.CIRPairedMomentLinear

/-! Reconstruct linear moment maps from their zeroth price traces and simultaneous bounds for the whole scalar jet. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

theorem boundedLinearMomentTraces_of_realization {X Y ι Θ κ : Type} {W : ι → Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    [∀ j, AddCommMonoid (W j)] [∀ j, Module ℝ (W j)]
    (k₀ : κ) (p : ∀ j, Θ → κ → Y → W j)
    (hl : ∀ j t, letI := δ.1; letI := δ.2; IsLinearMap ℝ (p j t k₀))
    (hp : ∀ y z, (∀ j t, p j t k₀ y = p j t k₀ z) → y = z)
    (a : ∀ j, Θ → κ → X → W j)
    (ha : ∀ j t, letI := σ.1; letI := σ.2; IsLinearMap ℝ (a j t k₀))
    (s : ℕ) {A C D : ℝ} (hA : 0 ≤ A) (hC : C ≤ A)
    (h : letI := σ.1; letI := δ.1; ∀ x, ∃ y,
      ‖y‖ ≤ max (C*‖x‖) ((s+2 : ℝ)*(D*‖x‖)) ∧ ∀ j t k, p j t k y = a j t k x) :
    HasBoundedLinearMomentTraces σ δ p a (max A ((s+2 : ℝ)*D)) := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  let R (x : X) (y : Y) := ∀ j t k, p j t k y = a j t k x
  have hc : RespectsLinearCombinations R := by
    intro x x' y y' w hy hy' c d hw
    apply hp
    intro j t
    rw [hw,(ha j t).map_add,(ha j t).map_smul,(ha j t).map_smul,
      (hl j t).map_add,(hl j t).map_smul,(hl j t).map_smul,hy,hy']
  refine exists_continuousLinearMap_of_relation hc (le_max_of_le_left hA) fun x => ?_
  obtain ⟨y,hy,he⟩ := h x
  refine ⟨y,hy.trans ?_,he⟩
  rw [← mul_assoc]
  exact max_le (mul_le_mul_of_nonneg_right (hC.trans (le_max_left _ _)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end DufetelleMath.MathematicalFinance
