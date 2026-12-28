/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTracePivotContinuity

/-! The Bochner state and the initial trace determine a continuous-pivot graph element. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {T : ℝ}

/-- Two continuous representatives of the same Bochner energy state agree
if they have the same initial value, including at the zero horizon. -/
theorem timeContinuousImageGraph_eq_of_energy_initial (hT : 0 ≤ T) (S : V →L[ℝ] H)
    (u v : timeContinuousImageGraph hT S) (he : u.val.2 = v.val.2)
    (hi : u.val.1 ⟨0,left_mem_Icc.mpr hT⟩ = v.val.1 ⟨0,left_mem_Icc.mpr hT⟩) : u = v := by
  let r := u.val.1-v.val.1
  let A := timeContinuousImageGraph hT S
  have hz : (r,(0 : Lp V 2 (volume.restrict (Ioc 0 T)))) ∈ A := by
    have h : (u-v).val ∈ A := (u-v).property
    change (r,u.val.2-v.val.2) ∈ A at h
    exact (congrArg (fun w : Lp V 2 (volume.restrict (Ioc 0 T)) => (r,w) ∈ A) (sub_eq_zero.mpr he)).mp h
  have h₀ : r ⟨0,left_mem_Icc.mpr hT⟩ = 0 := sub_eq_zero.mpr hi
  have hr : r = 0 := continuousPivotTrace_unique hT S 0 r 0 h₀ rfl hz A.zero_mem
  exact Subtype.ext (Prod.ext (sub_eq_zero.mp hr) he)

end DufetelleMath.Analysis
