/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointHorizontalAdjoint
import DufetelleMath.MathematicalFinance.CIRPerturbedDirectionRead

/-! Classical price derivative of the joint perturbation on the entire factor line. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "D" => (cirJointVarianceDirections T s : Type)

/-- The first coordinate of the price jet represents the classical derivative
even on nonpositive factor levels, by the zero extension. -/
theorem cirJointVarianceDx_eq (p : D) (t : Θ) (z : Z) :
    deriv (fun x => cirJointVarianceValue p t (x,z.2)) z.1 = cirJointMultiplier true p t z :=
  ((cirJointMultiplier_priceFibre p t).2.2.1 z.1 z.2).deriv

theorem cirJointVarianceDx_jointlyMeasurable (p : D) :
    Measurable (fun z : Θ × Z => deriv (fun x => cirJointVarianceValue p z.1 (x,z.2.2)) z.2.1) := by
  have he := funext fun z : Θ × Z => cirJointVarianceDx_eq p z.1 z.2
  rw [he]
  exact measurable_uncurry_of_continuous_of_measurable (u := cirJointMultiplier true p)
    (p.property.2.1 (0 : Fin (s+1)).succ) (cirJointMultiplier_measurable true p)

theorem cirJointVarianceDx_bound (p : D) (t : Θ) (z : Z) :
    ‖deriv (fun x => cirJointVarianceValue p t (x,z.2)) z.1‖ ≤ ‖p‖ := by
  rw [cirJointVarianceDx_eq]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero p.val ((0 : Fin (s+1)).succ,t,z)

theorem cirJointVarianceDx_linear (t : Θ) (z : Z) :
    IsLinearMap ℝ (fun p : D => deriv (fun x => cirJointVarianceValue p t (x,z.2)) z.1) := by
  rw [funext fun p : D => cirJointVarianceDx_eq p t z]
  exact cirJointMultiplier_linear true t z

end DufetelleMath.MathematicalFinance
