/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Recover a vector translation increment from scalar weak tests. -/

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace DufetelleMath.Analysis

variable {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- If a separating family of scalar tests identifies the right derivative
of a continuous vector path, its increments are the Bochner integrals of
that derivative. -/
theorem eq_integral_of_scalar_right_derivatives
    (f w : ℝ → X) (L : ι → X →L[ℝ] ℝ)
    (hSep : ∀ x : X, (∀ i, L i x = 0) → x = 0)
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hw : ContinuousOn w (uIcc a b))
    (h : ∀ i t, t ∈ Ico a b → HasDerivWithinAt (fun s => L i (f s)) (L i (w t)) (Ioi t) t) :
    f b-f a = ∫ t in a..b, w t := by
  apply sub_eq_zero.mp
  apply hSep
  intro i
  have hcont : ContinuousOn (fun t => L i (f t)) (Icc a b) := (L i).continuous.comp_continuousOn hf
  have hint : IntervalIntegrable (fun t => L i (w t)) volume a b :=
    ((L i).continuous.comp_continuousOn hw).intervalIntegrable
  have hEq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont (fun t ht => h i t ⟨ht.1.le,ht.2⟩) hint
  rw [map_sub,map_sub,← (L i).intervalIntegral_comp_comm hw.intervalIntegrable,hEq,sub_self]

/-- The same right-derivative criterion gives a bound on the vector
increment on the interval. -/
theorem norm_sub_le_of_scalar_right_derivatives
    (f w : ℝ → X) (L : ι → X →L[ℝ] ℝ)
    (hSep : ∀ x : X, (∀ i, L i x = 0) → x = 0)
    {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hw : ContinuousOn w (uIcc a b))
    (h : ∀ i t, t ∈ Ico a b → HasDerivWithinAt (fun s => L i (f s)) (L i (w t)) (Ioi t) t)
    {C : ℝ} (hC : ∀ t ∈ Ioc a b, ‖w t‖ ≤ C) :
    ‖f b-f a‖ ≤ C*(b-a) := by
  rw [eq_integral_of_scalar_right_derivatives f w L hSep hab hf hw h]
  simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
    norm_integral_le_of_norm_le_const (fun x hx => hC x (uIoc_of_le hab ▸ hx))

end DufetelleMath.Analysis
