/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedGraphPaths
import DufetelleMath.MathematicalFinance.CIRPairedOrbitSolution

/-! Evaluate a family of graph operators at a given displacement. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {F₀ F₁ G₀ G₁ Y₀ Y₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀]
  [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]

noncomputable def PairedGraphPaths.atShift (M : PairedGraphPaths F₀ F₁ G₀ G₁ Y₀ Y₁) (h : ℝ) :
    PairedGraphEquation F₀ F₁ G₀ G₁ Y₀ Y₁ where
  light := M.light h
  heavy := M.heavy h
  raw := M.raw h
  ranked g u := M.flux h g + M.rank h u

theorem PairedGraphPaths.realizes_of_shift
    (M : PairedGraphPaths F₀ F₁ G₀ G₁ Y₀ Y₁)
    (Q : ℝ → F₀ →L[ℝ] F₀) (R : ℝ → F₁ →L[ℝ] F₁)
    (S : ℝ → G₀ →L[ℝ] G₀) (T : ℝ → G₁ →L[ℝ] G₁)
    (P : PairedGraphEquation F₀ F₁ G₀ G₁ Y₀ Y₁)
    (h₀ : (M.atShift 0).light = P.light) (h₁ : (M.atShift 0).heavy = P.heavy)
    (he : ∀ f g u v, P.light u = P.raw f → P.heavy v = P.ranked g u → ∀ t,
      (M.atShift t).light (S t u) = (M.atShift t).raw (Q t f) ∧
      (M.atShift t).heavy (T t v) = (M.atShift t).ranked (R t g) (S t u)) :
    M.Realizes Q R S T P := ⟨h₀,h₁,he⟩

end DufetelleMath.MathematicalFinance
