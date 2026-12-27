/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ComplementarySectionEquiv
import Foundations.Analysis.TimeGraphBoundedSection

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

omit [IsFiniteMeasure μ] [NullSingletonClass μ] in
/-- A zero cross term remains zero on the two square-integrable coordinates. -/
theorem compLpL_comp_eq_zero_of_pointwise (P : X →L[ℝ] X₀) (I : X₁ →L[ℝ] X)
    (h : ∀ x, P (I x) = 0) (u : Lp X₁ 2 μ) : P.compLpL 2 μ (I.compLpL 2 μ u) = 0 := by
  apply Lp.ext
  filter_upwards [P.coeFn_compLpL (I.compLpL 2 μ u),I.coeFn_compLpL u,Lp.coeFn_zero X₀ 2 μ] with t hp hi hz
  exact hp.trans ((congrArg P hi).trans ((h (u t)).trans hz.symm))

/-- A spatial and dual zero cross term gives a zero cross term in the
corresponding graph maps. -/
theorem zeroTraceTimeGraphMap_comp_eq_zero_of_pointwise
    (J : X →L[ℝ] Y) (J₀ : X₀ →L[ℝ] Y₀) (J₁ : X₁ →L[ℝ] Y₁) (a : ℝ)
    (P : X →L[ℝ] X₀) (I : X₁ →L[ℝ] X) (Q : Y →L[ℝ] Y₀) (L : Y₁ →L[ℝ] Y)
    (hP : J₀.comp P = Q.comp J) (hI : J.comp I = L.comp J₁)
    (h₀ : ∀ x, P (I x) = 0) (h₁ : ∀ x, Q (L x) = 0)
    (g : zeroTraceTimeGraph (μ := μ) J₁ a) :
    zeroTraceTimeGraphMap J J₀ a P Q hP (zeroTraceTimeGraphMap J₁ J a I L hI g) = 0 := by
  apply Subtype.ext
  exact Prod.ext (compLpL_comp_eq_zero_of_pointwise P I h₀ g.val.1)
    (compLpL_comp_eq_zero_of_pointwise Q L h₁ g.val.2)

/-- Split the zero-trace time graph with two prescribed complementary
spatial sections and their corresponding dual sections. -/
noncomputable def zeroTraceTimeGraph_complementarySectionEquiv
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
    zeroTraceTimeGraph (μ := μ) J a ≃L[ℝ]
      zeroTraceTimeGraph (μ := μ) J₀ a × zeroTraceTimeGraph (μ := μ) J₁ a :=
  complementarySectionEquiv
    (zeroTraceTimeGraphMap J J₀ a P₀ Q₀ hP₀) (zeroTraceTimeGraphMap J₀ J a I₀ L₀ hI₀)
    (zeroTraceTimeGraphMap J J₁ a P₁ Q₁ hP₁) (zeroTraceTimeGraphMap J₁ J a I₁ L₁ hI₁)
    (DFunLike.congr_fun (zeroTraceTimeGraphMap_section J J₀ a P₀ I₀ Q₀ L₀ hP₀ hI₀
      (ContinuousLinearMap.ext hp₀) (ContinuousLinearMap.ext hq₀)))
    (DFunLike.congr_fun (zeroTraceTimeGraphMap_section J J₁ a P₁ I₁ Q₁ L₁ hP₁ hI₁
      (ContinuousLinearMap.ext hp₁) (ContinuousLinearMap.ext hq₁)))
    (zeroTraceTimeGraphMap_comp_eq_zero_of_pointwise J J₀ J₁ a P₀ I₁ Q₀ L₁ hP₀ hI₁ hz₀ hw₀)
    (zeroTraceTimeGraphMap_comp_eq_zero_of_pointwise J J₁ J₀ a P₁ I₀ Q₁ L₀ hP₁ hI₀ hz₁ hw₁)
    (zeroTraceTimeGraphMap_reconstruct_of_complementarySections J J₀ J₁ a P₀ I₀ P₁ I₁ Q₀ L₀ Q₁ L₁
      hP₀ hP₁ hI₀ hI₁ hs ht)

omit [IsFiniteMeasure μ] [NullSingletonClass μ] in
/-- Split square-integrable paths using the underlying complementary sections. -/
noncomputable def complementarySectionEquivLp
    (P₀ : X →L[ℝ] X₀) (I₀ : X₀ →L[ℝ] X) (P₁ : X →L[ℝ] X₁) (I₁ : X₁ →L[ℝ] X)
    (hp₀ : ∀ x, P₀ (I₀ x) = x) (hp₁ : ∀ x, P₁ (I₁ x) = x)
    (hz₀ : ∀ x, P₀ (I₁ x) = 0) (hz₁ : ∀ x, P₁ (I₀ x) = 0)
    (hs : ∀ x, I₀ (P₀ x)+I₁ (P₁ x) = x) : Lp X 2 μ ≃L[ℝ] Lp X₀ 2 μ × Lp X₁ 2 μ := by
  refine complementarySectionEquiv (P₀.compLpL 2 μ) (I₀.compLpL 2 μ) (P₁.compLpL 2 μ) (I₁.compLpL 2 μ)
    ?_ ?_ (compLpL_comp_eq_zero_of_pointwise P₀ I₁ hz₀) (compLpL_comp_eq_zero_of_pointwise P₁ I₀ hz₁)
    (compLpL_reconstruct_of_complementarySections P₀ I₀ P₁ I₁ hs)
  · intro f
    have h := compLpL_comp_eq_of_pointwise P₀ I₀ (ContinuousLinearMap.id ℝ X₀) hp₀ f
    rwa [compLpL_id] at h
  · intro f
    have h := compLpL_comp_eq_of_pointwise P₁ I₁ (ContinuousLinearMap.id ℝ X₁) hp₁ f
    rwa [compLpL_id] at h

end DufetelleMath.Analysis
