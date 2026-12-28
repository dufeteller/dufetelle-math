/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.AnalyticMarkedPropagation

/-! Analytic dependence on a bounded spatial action. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {X W Z H P : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Correct a bounded lift by an affine inverse, then observe the
correction through any fixed bounded map. -/
theorem analyticAt_affine_action_correction (D : X →L[ℝ] Z) (Q : X →L[ℝ] W)
    (L₀ : W →L[ℝ] Z) (B : H →L[ℝ] W) (R : H →L[ℝ] P) (S : X →L[ℝ] P)
    {L : W →L[ℝ] Z} (hi : (D + L.comp Q).IsInvertible) :
    AnalyticAt ℝ (fun A : W →L[ℝ] Z =>
      R - S.comp ((D + A.comp Q).inverse.comp ((A-L₀).comp B))) L := by
  let E := fun A : W →L[ℝ] Z => D + A.comp Q
  have hQ : AnalyticAt ℝ (fun _ : W →L[ℝ] Z => Q) L := analyticAt_const
  have hE : AnalyticAt ℝ E L := analyticAt_const.add (analyticAt_clm_comp analyticAt_id hQ)
  have hI : AnalyticAt ℝ (fun A => (E A).inverse) L :=
    AnalyticAt.comp (f := E) (analyticAt_clm_inverse hi) hE
  have hB : AnalyticAt ℝ (fun A : W →L[ℝ] Z => (A-L₀).comp B) L :=
    analyticAt_clm_comp (analyticAt_id.sub analyticAt_const) analyticAt_const
  exact analyticAt_const.sub (analyticAt_clm_comp analyticAt_const (analyticAt_clm_comp hI hB))

end DufetelleMath.Analysis
