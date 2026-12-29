/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenContinuity

/-! Linear dependence of the frozen price, slope and mixed increments. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T C : ℝ}
local notation "Θ" => Icc (0:ℝ) T

/-- A family parametrized by a normed space with a bound proportional
to the parameter norm. The bound is used only to define the multipliers. -/
structure IsCIRMovingLinearFamily (m : ∀ z : E, Θ → CIRMovingIncrementAt (C * ‖z‖)) : Prop where
  regular : ∀ z, HasCIRMovingIncrementPath (m z)
  price : ∀ t x y (r : ℝ) v, (m (x+r • y) t).p v = (m x t).p v + r * (m y t).p v
  slope : ∀ t x y (r : ℝ) v, deriv (m (x+r • y) t).p v =
    deriv (m x t).p v + r * deriv (m y t).p v
  mixed : ∀ t x y (r : ℝ) v, (m (x+r • y) t).q v = (m x t).q v + r * (m y t).q v

/-- The spatial slope automatically has the same linear dependence as
the first scalar component. -/
theorem isCIRMovingLinearFamily_of_price
    (m : ∀ z : E, Θ → CIRMovingIncrementAt (C * ‖z‖))
    (h : ∀ z, HasCIRMovingIncrementPath (m z))
    (hd : ∀ z t, Differentiable ℝ (m z t).p)
    (hp : ∀ t x y (r : ℝ) v, (m (x+r • y) t).p v = (m x t).p v + r * (m y t).p v)
    (hq : ∀ t x y (r : ℝ) v, (m (x+r • y) t).q v = (m x t).q v + r * (m y t).q v) :
    IsCIRMovingLinearFamily m := by
  refine ⟨h,hp,?_,hq⟩
  intro t x y r v
  have he : (m (x+r • y) t).p = fun z => (m x t).p z + r * (m y t).p z :=
    funext (hp t x y r)
  rw [he]
  exact ((hd x t v).hasDerivAt.add ((hd y t v).hasDerivAt.const_mul r)).deriv

end DufetelleMath.MathematicalFinance
