/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerOperatorComposition
import Foundations.Analysis.TimePrimitiveLp

/-! Decompositions with two specified complementary energy coordinates. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- Two projections and their sections give a continuous linear decomposition
if each projection annihilates the image of the other section. -/
noncomputable def complementarySectionEquiv {X X₀ X₁ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    (P₀ : X →L[ℝ] X₀) (I₀ : X₀ →L[ℝ] X) (P₁ : X →L[ℝ] X₁) (I₁ : X₁ →L[ℝ] X)
    (h₀ : ∀ x, P₀ (I₀ x) = x) (h₁ : ∀ x, P₁ (I₁ x) = x)
    (hz₀ : ∀ x, P₀ (I₁ x) = 0) (hz₁ : ∀ x, P₁ (I₀ x) = 0)
    (hs : ∀ x, I₀ (P₀ x)+I₁ (P₁ x) = x) : X ≃L[ℝ] X₀ × X₁ :=
  ContinuousLinearEquiv.equivOfInverse (P₀.prod P₁)
    (I₀.comp (ContinuousLinearMap.fst ℝ X₀ X₁)+I₁.comp (ContinuousLinearMap.snd ℝ X₀ X₁))
    hs (fun (x₀,x₁) => Prod.ext (by show P₀ (I₀ x₀+I₁ x₁) = x₀; rw [map_add,h₀,hz₀,add_zero])
      (by show P₁ (I₀ x₀+I₁ x₁) = x₁; rw [map_add,hz₁,h₁,zero_add]))

/-- The inverse reconstructs the state by adding the two chosen sections. -/
theorem complementarySectionEquiv_symm_apply {X X₀ X₁ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    (P₀ : X →L[ℝ] X₀) (I₀ : X₀ →L[ℝ] X) (P₁ : X →L[ℝ] X₁) (I₁ : X₁ →L[ℝ] X)
    (h₀ : ∀ x, P₀ (I₀ x) = x) (h₁ : ∀ x, P₁ (I₁ x) = x)
    (hz₀ : ∀ x, P₀ (I₁ x) = 0) (hz₁ : ∀ x, P₁ (I₀ x) = 0)
    (hs : ∀ x, I₀ (P₀ x)+I₁ (P₁ x) = x) (u : X₀ × X₁) :
    (complementarySectionEquiv P₀ I₀ P₁ I₁ h₀ h₁ hz₀ hz₁ hs).symm u = I₀ u.1+I₁ u.2 := rfl

/-- The first coordinate is the specified first projection. -/
theorem complementarySectionEquiv_fst {X X₀ X₁ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    (P₀ : X →L[ℝ] X₀) (I₀ : X₀ →L[ℝ] X) (P₁ : X →L[ℝ] X₁) (I₁ : X₁ →L[ℝ] X)
    (h₀ : ∀ x, P₀ (I₀ x) = x) (h₁ : ∀ x, P₁ (I₁ x) = x)
    (hz₀ : ∀ x, P₀ (I₁ x) = 0) (hz₁ : ∀ x, P₁ (I₀ x) = 0)
    (hs : ∀ x, I₀ (P₀ x)+I₁ (P₁ x) = x) (u : X) :
    (complementarySectionEquiv P₀ I₀ P₁ I₁ h₀ h₁ hz₀ hz₁ hs u).1 = P₀ u := rfl

/-- The second coordinate is the specified second projection. -/
theorem complementarySectionEquiv_snd {X X₀ X₁ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    (P₀ : X →L[ℝ] X₀) (I₀ : X₀ →L[ℝ] X) (P₁ : X →L[ℝ] X₁) (I₁ : X₁ →L[ℝ] X)
    (h₀ : ∀ x, P₀ (I₀ x) = x) (h₁ : ∀ x, P₁ (I₁ x) = x)
    (hz₀ : ∀ x, P₀ (I₁ x) = 0) (hz₁ : ∀ x, P₁ (I₀ x) = 0)
    (hs : ∀ x, I₀ (P₀ x)+I₁ (P₁ x) = x) (u : X) :
    (complementarySectionEquiv P₀ I₀ P₁ I₁ h₀ h₁ hz₀ hz₁ hs u).2 = P₁ u := rfl

variable {X X₀ X₁ Y Y₀ Y₁ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    {μ : Measure ℝ} [IsFiniteMeasure μ] [NullSingletonClass μ]

/-- Pointwise reconstruction by two bounded sections also reconstructs
square-integrable paths. -/
theorem compLpL_reconstruct_of_complementarySections
    (P₀ : X →L[ℝ] X₀) (I₀ : X₀ →L[ℝ] X) (P₁ : X →L[ℝ] X₁) (I₁ : X₁ →L[ℝ] X)
    (hs : ∀ x, I₀ (P₀ x)+I₁ (P₁ x) = x) (u : Lp X 2 μ) :
    I₀.compLpL 2 μ (P₀.compLpL 2 μ u)+I₁.compLpL 2 μ (P₁.compLpL 2 μ u) = u := by
  have h : I₀.comp P₀+I₁.comp P₁ = ContinuousLinearMap.id ℝ X := ContinuousLinearMap.ext hs
  have h₀ := DFunLike.congr_fun (compLpL_comp μ 2 I₀ P₀) u
  have h₁ := DFunLike.congr_fun (compLpL_comp μ 2 I₁ P₁) u
  simp only [ContinuousLinearMap.comp_apply] at h₀ h₁
  rw [← h₀,← h₁]
  change ((I₀.comp P₀).compLpL 2 μ+(I₁.comp P₁).compLpL 2 μ) u = _
  rw [← ContinuousLinearMap.add_compLpL,h,compLpL_id]
  rfl

/-- A pointwise composition that is the identity or zero keeps the same
identity after time integration. -/
theorem compLpL_comp_eq_of_pointwise (P : X →L[ℝ] X₀) (I : X₁ →L[ℝ] X) (D : X₁ →L[ℝ] X₀)
    (h : ∀ x, P (I x) = D x) (u : Lp X₁ 2 μ) :
    P.compLpL 2 μ (I.compLpL 2 μ u) = D.compLpL 2 μ u := by
  have he := DFunLike.congr_fun (compLpL_comp μ 2 P I) u
  simp only [ContinuousLinearMap.comp_apply] at he
  rwa [show P.comp I = D from ContinuousLinearMap.ext h,eq_comm] at he

/-- Reconstruct the entire zero-trace time graph by componentwise
reconstruction of both the spatial state and its dual derivative. -/
theorem zeroTraceTimeGraphMap_reconstruct_of_complementarySections
    [CompleteSpace Y] [CompleteSpace Y₀] [CompleteSpace Y₁]
    (J : X →L[ℝ] Y) (J₀ : X₀ →L[ℝ] Y₀) (J₁ : X₁ →L[ℝ] Y₁) (a : ℝ)
    (P₀ : X →L[ℝ] X₀) (I₀ : X₀ →L[ℝ] X) (P₁ : X →L[ℝ] X₁) (I₁ : X₁ →L[ℝ] X)
    (Q₀ : Y →L[ℝ] Y₀) (L₀ : Y₀ →L[ℝ] Y) (Q₁ : Y →L[ℝ] Y₁) (L₁ : Y₁ →L[ℝ] Y)
    (hP₀ : J₀.comp P₀ = Q₀.comp J) (hP₁ : J₁.comp P₁ = Q₁.comp J)
    (hI₀ : J.comp I₀ = L₀.comp J₀) (hI₁ : J.comp I₁ = L₁.comp J₁)
    (hs : ∀ x, I₀ (P₀ x)+I₁ (P₁ x) = x) (ht : ∀ y, L₀ (Q₀ y)+L₁ (Q₁ y) = y)
    (g : zeroTraceTimeGraph (μ := μ) J a) :
    zeroTraceTimeGraphMap J₀ J a I₀ L₀ hI₀ (zeroTraceTimeGraphMap J J₀ a P₀ Q₀ hP₀ g) +
      zeroTraceTimeGraphMap J₁ J a I₁ L₁ hI₁ (zeroTraceTimeGraphMap J J₁ a P₁ Q₁ hP₁ g) = g := by
  apply Subtype.ext
  exact Prod.ext
    (compLpL_reconstruct_of_complementarySections P₀ I₀ P₁ I₁ hs g.val.1)
    (compLpL_reconstruct_of_complementarySections Q₀ L₀ Q₁ L₁ ht g.val.2)

end DufetelleMath.Analysis
