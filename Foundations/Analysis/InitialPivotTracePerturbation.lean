/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticMarkedPropagation
import Foundations.Analysis.DenseInitialPivotState

/-! Analytic frozen propagation by correction of a reference pivot evolution. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ}

local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "A" => (Lp (V →L[ℝ] Y) ⊤ τ : Type _)
local notation "U" => (Lp V 2 τ : Type _)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "P" => C(Icc (0 : ℝ) T,H)

/-- Relative to a known reference trace and state propagation, the perturbed
trace is obtained by solving its zero-trace correction with the changed form. -/
noncomputable def correctedInitialPivotTrace (hT : 0 ≤ T) (S : V →L[ℝ] H) (a₀ : A)
    (R : H →L[ℝ] P) (X : H →L[ℝ] U) (a : A) : H →L[ℝ] P :=
  let T₀ := zeroTracePivotTrace hT S
  let E := zeroTraceEvolutionOfClass (hilbertPivotMass S) a
  let L := lpTopOperatorFamily τ 2 (a-a₀)
  R-T₀.comp (E.inverse.comp (L.comp X))

/-- For an invertible zero-trace evolution, its pivot trace correction is
analytic in the bounded form-class coefficient near the reference. -/
theorem analyticAt_correctedInitialPivotTrace (hT : 0 ≤ T) (S : V →L[ℝ] H) (a₀ : A)
    (R : H →L[ℝ] P) (X : H →L[ℝ] U)
    (hInv : (zeroTraceEvolutionOfClass (hilbertPivotMass S) a₀).IsInvertible) :
    AnalyticAt ℝ (correctedInitialPivotTrace hT S a₀ R X) a₀ := by
  let J := hilbertPivotMass S
  let E := zeroTraceEvolutionOfClass (T := T) J
  let G := zeroTraceTimeGraph (μ := τ) J 0
  let Q : A →L[ℝ] (G →L[ℝ] F) := zeroTraceEvolutionSpatialClassMap (T := T) J
  let E₀ := E 0
  let T₀ := zeroTracePivotTrace hT S
  let L : A →L[ℝ] U →L[ℝ] F := lpTopOperatorFamily τ 2
  have hE (a : A) : E a = E₀+Q a := by
    change zeroTraceEvolutionOfClass J a = zeroTraceEvolutionOfClass J (0 : A)+zeroTraceEvolutionSpatialClassMap J a
    simp only [zeroTraceEvolutionOfClass,map_zero,add_zero]
  let _ : CompleteSpace (zeroTraceTimeGraph (μ := τ) J 0) := completeSpace_zeroTraceTimeGraph J 0
  have hQ : AnalyticAt ℝ (Q : A → G →L[ℝ] F) a₀ :=
    @ContinuousLinearMap.analyticAt ℝ _ A _ _ (G →L[ℝ] F) _ _ Q a₀
  have he : AnalyticAt ℝ E a₀ := by
    rw [show E = fun a => E₀+Q a from funext hE]
    exact analyticAt_const.add hQ
  have hi : AnalyticAt ℝ (fun a => (E a).inverse) a₀ := (analyticAt_clm_inverse hInv).comp he
  have hsub : AnalyticAt ℝ (fun a : A => a-a₀) a₀ := analyticAt_id.sub analyticAt_const
  have hl : AnalyticAt ℝ (L : A → U →L[ℝ] F) (a₀-a₀) :=
    @ContinuousLinearMap.analyticAt ℝ _ A _ _ (U →L[ℝ] F) _ _ L (a₀-a₀)
  have hf : AnalyticAt ℝ (fun a : A => L (a-a₀)) a₀ :=
    AnalyticAt.comp (f := fun a : A => a-a₀) hl hsub
  have hX : AnalyticAt ℝ (fun _ : A => X) a₀ := analyticAt_const
  have ht : AnalyticAt ℝ (fun _ : A => T₀) a₀ := analyticAt_const
  exact analyticAt_const.sub (analyticAt_clm_comp ht (analyticAt_clm_comp hi (analyticAt_clm_comp hf hX)))

end DufetelleMath.Analysis
