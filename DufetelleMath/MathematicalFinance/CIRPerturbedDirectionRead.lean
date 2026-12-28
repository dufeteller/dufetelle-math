/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorDirections
import DufetelleMath.MathematicalFinance.CIRJointVarianceDirections
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Jointly measurable coefficients on the entire factor line. -/

open MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "D" => cirFactorDirections T

/-- Pointwise continuity in time suffices for joint measurability on the
closed time interval and the entire price-factor plane. -/
theorem cirJointVarianceValue_jointlyMeasurable (p : cirJointVarianceDirections T s) :
    Measurable (fun z : Θ × ℝ × ℝ => cirJointVarianceValue p z.1 z.2) :=
  measurable_uncurry_of_continuous_of_measurable (u := cirJointVarianceValue p)
    (p.property.2.1 0) (cirJointVarianceValue_measurable p)

/-- The factor profiles need only be continuous in the interior at each
date. Their prescribed zero extension fixes the boundary values. -/
private theorem measurableFactorProfile (f : Θ → ℝ → ℝ)
    (ht : ∀ y, Continuous (fun t => f t y))
    (hc : ∀ t, ContinuousOn (f t) (Ioi 0))
    (hz : ∀ t y, y ≤ 0 → f t y = 0) :
    Measurable (fun z : Θ × ℝ => f z.1 z.2) := by
  refine measurable_uncurry_of_continuous_of_measurable (u := f) ht fun t => ?_
  refine measurable_of_restrict_of_restrict_compl measurableSet_Ioi
    (hc t).domRestrict.measurable ?_
  have h : (Ioi (0 : ℝ))ᶜ.domRestrict (f t) = fun _ => 0 :=
    funext fun y => hz t y.val (le_of_not_gt y.prop)
  rw [h]
  exact measurable_const

theorem cirFactorDirectionE_jointlyMeasurable (p : D) :
    Measurable (fun z : Θ × ℝ => cirFactorDirectionE p z.1 z.2) :=
  measurableFactorProfile (cirFactorDirectionE p) (p.property.2.2.1 0)
    (fun t => (p.property.1 t).continuousOn) (p.property.2.2.2.2 0)

theorem cirFactorDirectionB_jointlyMeasurable (p : D) :
    Measurable (fun z : Θ × ℝ => cirFactorDirectionB p z.1 z.2) :=
  measurableFactorProfile (cirFactorDirectionB p) (p.property.2.2.1 1)
    (fun t => (p.property.2.1 t).continuousOn) (p.property.2.2.2.2 1)

/-- The Euler derivative is read from the bounded jet. No control of the
unweighted derivative near zero is used. -/
theorem cirFactorDirectionD_jointlyMeasurable (p : D) :
    Measurable (fun z : Θ × ℝ => cirFactorDirectionD p z.1 z.2) := by
  refine measurableFactorProfile (cirFactorDirectionD p) (p.property.2.2.1 2)
    (fun t => ?_) (p.property.2.2.2.2 2)
  have hd : ContDiffOn ℝ ∞ (deriv (cirFactorDirectionE p t)) (Ioi 0) :=
    ((cirFactorDirections_spec p).1.smooth t).deriv_of_isOpen isOpen_Ioi (by simp)
  rw [funext (cirFactorDirectionD_eq p t)]
  exact continuousOn_id.mul hd.continuousOn

theorem cirFactorDirectionE_bound (p : D) (t : Θ) (y : ℝ) :
    ‖cirFactorDirectionE p t y‖ ≤ ‖p‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero p.val (0,t,y)

theorem cirFactorDirectionB_bound (p : D) (t : Θ) (y : ℝ) :
    ‖cirFactorDirectionB p t y‖ ≤ ‖p‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero p.val (1,t,y)

theorem cirFactorDirectionD_bound (p : D) (t : Θ) (y : ℝ) :
    ‖cirFactorDirectionD p t y‖ ≤ ‖p‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero p.val (2,t,y)

end DufetelleMath.MathematicalFinance
