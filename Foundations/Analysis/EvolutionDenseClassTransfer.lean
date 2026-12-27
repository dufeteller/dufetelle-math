/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass
import Foundations.Analysis.EvolutionDenseTestTransfer

/-! Dense-test transfer directly on bounded Bochner coefficient classes. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "D" X => (X →L[ℝ] ℝ)
local notation "S" X => (Lp (X →L[ℝ] D X) ⊤ τ : Type _)
local notation "F" X => (Lp (D X) 2 τ : Type _)

/-- The state of a bounded-class evolution restricts through a matching
mass, form and load on a dense family of tests. -/
theorem exists_zeroTraceEvolutionOfClass_of_transferred_tests
    (Q : Y →L[ℝ] X) (J : X →L[ℝ] D X) (K : Y →L[ℝ] D Y) (A : S X) (B : S Y)
    (g₁ : zeroTraceTimeGraph (μ := τ) K 0) (f₀ : F X) (f₁ : F Y)
    (hg₁ : zeroTraceEvolutionOfClass K B g₁ = f₁)
    (v : ℕ → X) (w : ℕ → Y) (hv : DenseRange v)
    (hMass : ∀ n y, J (Q y) (v n) = K y (w n))
    (hForm : ∀ n, ∀ᵐ t ∂τ, ∀ y, A t (Q y) (v n) = B t y (w n))
    (hLoad : ∀ n, ∀ᵐ t ∂τ, f₀ t (v n) = f₁ t (w n)) :
    ∃ g₀ : zeroTraceTimeGraph (μ := τ) J 0,
      zeroTraceEvolutionOfClass J A g₀ = f₀ ∧ g₀.val.1 = Q.compLpL 2 τ g₁.val.1 := by
  have hA := Lp.aestronglyMeasurable A
  have hB := Lp.aestronglyMeasurable B
  have hC₀ := ae_norm_le_boundedBochnerClass A
  have hC₁ := ae_norm_le_boundedBochnerClass B
  have eA := zeroTraceEvolutionOfClass_eq J A (fun t => A t) hA ‖A‖₊ hC₀ (EventuallyEq.refl _ _)
  have eB := zeroTraceEvolutionOfClass_eq K B (fun t => B t) hB ‖B‖₊ hC₁ (EventuallyEq.refl _ _)
  have he₁ : zeroTraceEvolutionOperator K (fun t => B t) hB ‖B‖₊ hC₁ g₁ = f₁ :=
    (DFunLike.congr_fun eB.symm g₁).trans hg₁
  obtain ⟨g₀,hg₀,hState⟩ := exists_zeroTraceEvolutionOperator_of_transferred_tests Q J K
    (fun t => A t) (fun t => B t) hA hB ‖A‖₊ ‖B‖₊ hC₀ hC₁ g₁ f₀ f₁ he₁ v w hv hMass hForm hLoad
  exact ⟨g₀,(DFunLike.congr_fun eA g₀).trans hg₀,hState⟩

end DufetelleMath.Analysis
