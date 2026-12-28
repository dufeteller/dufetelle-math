/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarIntegralProductRule
import LSV.ScalarPathGeneratorAction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A bounded-horizon multiplier with continuous derivative has a global C¹ extension. -/

open Set
open scoped Interval

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LSV

/-- Extend the time derivative by endpoint values, then integrate. The function
and derivative agree with the original multiplier at every date of the horizon. -/
theorem exists_timeMultiplierExtension {T : ℝ} (hT : 0 ≤ T) (c c' : ℝ → ℝ)
    (hc' : ContinuousOn c' (Icc 0 T)) (hD : ∀ t ∈ Icc 0 T, HasDerivAt c (c' t) t) :
    ∃ C C' : ℝ → ℝ, Continuous C ∧ Continuous C' ∧ (∀ t, HasDerivAt C (C' t) t) ∧
      EqOn C c (Icc 0 T) ∧ EqOn C' c' (Icc 0 T) := by
  let C' (t : ℝ) := c' (scalarTimeClamp T hT t).val
  let C (t : ℝ) := c 0+∫ r in (0 : ℝ)..t,C' r
  have hC' : Continuous C' := hc'.comp_continuous
    (continuous_subtype_val.comp (scalarTimeClamp T hT).continuous) (fun _ => Subtype.property _)
  have he' : EqOn C' c' (Icc 0 T) := by
    intro t ht
    change c' (max 0 (min T t)) = c' t
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have hCD (t : ℝ) : HasDerivAt C (C' t) t := (hC'.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  refine ⟨C,C',continuous_iff_continuousAt.mpr (fun t => (hCD t).continuousAt),hC',hCD,?_,he'⟩
  intro t ht
  have hsub : uIcc (0 : ℝ) t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
  change c 0+(∫ r in (0 : ℝ)..t,C' r) = c t
  rw [intervalIntegral.integral_congr (fun r hr => he' (hsub hr)),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hD r (hsub hr)) (hc'.mono hsub).intervalIntegrable]
  ring

end LSV
