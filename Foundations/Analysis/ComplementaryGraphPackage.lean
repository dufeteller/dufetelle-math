/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ComplementaryTimeGraphEquiv

/-! Decomposition of zero-trace time graphs into two specified components. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {X X₀ X₁ Y Y₀ Y₁ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁]
    {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- The two graph coordinates together with their projection and section identities. -/
noncomputable def zeroTraceTimeGraph_complementarySectionPackage
    (J : X →L[ℝ] Y) (J₀ : X₀ →L[ℝ] Y₀) (J₁ : X₁ →L[ℝ] Y₁) (a : ℝ)
    (P₀ : X →L[ℝ] X₀) (I₀ : X₀ →L[ℝ] X) (P₁ : X →L[ℝ] X₁) (I₁ : X₁ →L[ℝ] X)
    (Q₀ : Y →L[ℝ] Y₀) (L₀ : Y₀ →L[ℝ] Y) (Q₁ : Y →L[ℝ] Y₁) (L₁ : Y₁ →L[ℝ] Y)
    (hP₀ : J₀.comp P₀ = Q₀.comp J) (hP₁ : J₁.comp P₁ = Q₁.comp J)
    (hI₀ : J.comp I₀ = L₀.comp J₀) (hI₁ : J.comp I₁ = L₁.comp J₁)
    (hp₀ : ∀ x, P₀ (I₀ x) = x) (hp₁ : ∀ x, P₁ (I₁ x) = x)
    (hq₀ : ∀ y, Q₀ (L₀ y) = y) (hq₁ : ∀ y, Q₁ (L₁ y) = y)
    (hz₀ : ∀ x, P₀ (I₁ x) = 0) (hz₁ : ∀ x, P₁ (I₀ x) = 0)
    (hw₀ : ∀ y, Q₀ (L₁ y) = 0) (hw₁ : ∀ y, Q₁ (L₀ y) = 0)
    (hs : ∀ x, I₀ (P₀ x)+I₁ (P₁ x) = x) (ht : ∀ y, L₀ (Q₀ y)+L₁ (Q₁ y) = y) :
    {U : zeroTraceTimeGraph (μ := μ) J a ≃L[ℝ]
        zeroTraceTimeGraph (μ := μ) J₀ a × zeroTraceTimeGraph (μ := μ) J₁ a //
      (∀ g, (U g).1 = zeroTraceTimeGraphMap J J₀ a P₀ Q₀ hP₀ g) ∧
      (∀ g, U.symm (0,g) = zeroTraceTimeGraphMap J₁ J a I₁ L₁ hI₁ g)} := by
  refine ⟨zeroTraceTimeGraph_complementarySectionEquiv J J₀ J₁ a P₀ I₀ P₁ I₁ Q₀ L₀ Q₁ L₁
    hP₀ hP₁ hI₀ hI₁ hp₀ hp₁ hq₀ hq₁ hz₀ hz₁ hw₀ hw₁ hs ht,?_⟩
  constructor
  · intro g
    rfl
  · intro g
    change zeroTraceTimeGraphMap J₀ J a I₀ L₀ hI₀ 0+zeroTraceTimeGraphMap J₁ J a I₁ L₁ hI₁ g = _
    rw [map_zero,zero_add]

omit [IsFiniteMeasure μ] [NullSingletonClass μ] in
/-- The Bochner splitting together with its two specified coordinate maps. -/
noncomputable def complementarySectionPackageLp
    (P₀ : X →L[ℝ] X₀) (I₀ : X₀ →L[ℝ] X) (P₁ : X →L[ℝ] X₁) (I₁ : X₁ →L[ℝ] X)
    (hp₀ : ∀ x, P₀ (I₀ x) = x) (hp₁ : ∀ x, P₁ (I₁ x) = x)
    (hz₀ : ∀ x, P₀ (I₁ x) = 0) (hz₁ : ∀ x, P₁ (I₀ x) = 0)
    (hs : ∀ x, I₀ (P₀ x)+I₁ (P₁ x) = x) :
    {U : Lp X 2 μ ≃L[ℝ] Lp X₀ 2 μ × Lp X₁ 2 μ //
      (∀ u, (U u).1 = P₀.compLpL 2 μ u) ∧
      (∀ u, (U (I₁.compLpL 2 μ u)).2 = u)} := by
  refine ⟨complementarySectionEquivLp P₀ I₀ P₁ I₁ hp₀ hp₁ hz₀ hz₁ hs,?_⟩
  constructor
  · intro u
    rfl
  · intro u
    change P₁.compLpL 2 μ (I₁.compLpL 2 μ u) = u
    have he := compLpL_comp_eq_of_pointwise P₁ I₁ (ContinuousLinearMap.id ℝ X₁) hp₁ u
    rwa [compLpL_id] at he

end DufetelleMath.Analysis
