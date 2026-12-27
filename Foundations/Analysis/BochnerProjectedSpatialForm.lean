/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass

/-! Project bounded Bochner forms on the state variable. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace DufetelleMath.Analysis

variable {X Y α : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace α] {μ : Measure α}

local notation "S" => (Lp (X →L[ℝ] Y) ⊤ μ : Type _)

/-- Precomposition by a fixed state endomorphism is bounded on spatial form classes. -/
noncomputable def bochnerFormPrecompose (D : X →L[ℝ] X) : S →L[ℝ] S :=
  ((ContinuousLinearMap.compL ℝ X X Y).flip D).compLpL ⊤ μ

/-- Precomposition by a map commuting with state translation preserves the spatial transport identity. -/
theorem bochnerFormPrecompose_intertwines (D P : X →L[ℝ] X) (Q : Y →L[ℝ] Y)
    (hD : D.comp P = P.comp D) (A B : S)
    (h : ∀ᵐ t ∂μ, (A t).comp P = Q.comp (B t)) :
    ∀ᵐ t ∂μ, ((bochnerFormPrecompose D) A t).comp P = Q.comp ((bochnerFormPrecompose D) B t) := by
  let f := (ContinuousLinearMap.compL ℝ X X Y).flip D
  filter_upwards [h,f.coeFn_compLpL A,f.coeFn_compLpL B] with t ht htA htB
  have hA : bochnerFormPrecompose D A t = (A t).comp D := htA
  have hB : bochnerFormPrecompose D B t = (B t).comp D := htB
  rw [hA,hB,ContinuousLinearMap.comp_assoc,hD,← ContinuousLinearMap.comp_assoc,ht,
    ContinuousLinearMap.comp_assoc]

/-- The sum of two intertwining bounded form classes also intertwines. -/
theorem bochnerFormAdd_intertwines (P : X →L[ℝ] X) (Q : Y →L[ℝ] Y) (A B C D : S)
    (h : ∀ᵐ t ∂μ, (A t).comp P = Q.comp (B t))
    (h' : ∀ᵐ t ∂μ, (C t).comp P = Q.comp (D t)) :
    ∀ᵐ t ∂μ, ((A+C : S) t).comp P = Q.comp ((B+D : S) t) := by
  filter_upwards [h,h',Lp.coeFn_add A C,Lp.coeFn_add B D] with t ht ht' hAC hBD
  rw [hAC,hBD,Pi.add_apply,Pi.add_apply,ContinuousLinearMap.add_comp,ContinuousLinearMap.comp_add,ht,ht']

end DufetelleMath.Analysis
