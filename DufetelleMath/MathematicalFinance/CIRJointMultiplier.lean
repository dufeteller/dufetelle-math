/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedJointPivotProduct
import DufetelleMath.MathematicalFinance.CIRJointDirectionProduct

/-! Value and horizontal derivative of a joint perturbation as physical multipliers. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate T : ℝ} {s n : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "D[" k "]" => (cirJointVarianceDirections T k : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "," w "]" => cirEnergyMeasure ν rate (i : ℝ) w
local notation "Y[" w "]" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 μ[i,w]) 2 τ)

/-- Select either the value or its first horizontal derivative, with the
same zero extension as the underlying price jet. -/
noncomputable def cirJointMultiplier (dx : Bool) (p : D[s]) (t : Θ) (z : State) : ℝ :=
  p.val (if dx then (0 : Fin (s+1)).succ else 0,t,z)

theorem cirJointMultiplier_value (p : D[s]) : cirJointMultiplier false p = cirJointVarianceValue p :=
  rfl

theorem cirJointMultiplier_derivative (p : D[s]) (t : Θ) (x y : ℝ) (hy : 0 < y) :
    cirJointMultiplier true p t (x,y) = cirJointPriceDerivative (cirJointVarianceValue p) t (x,y) :=
  (p.property.2.2.1 0 t x y hy).deriv.symm

theorem cirJointMultiplier_linear (dx : Bool) (t : Θ) (z : State) :
    IsLinearMap ℝ (fun p : D[s] => cirJointMultiplier dx p t z) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

variable (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)

include hν hr in
/-- Uniform product estimate for either multiplier on both weights. -/
theorem cirJointMultiplier_pivots (dx : Bool) (p : D[n+1])
    {u : Y[false]} {v : Y[true]} {B : ℝ} (hu : IsCIRTwoWeightPivotJet u v n B B) :
    HasCIRJointPivotProduct (ν := ν) (rate := rate) hT (cirJointMultiplier dx p) u v n
      (2^(n+1)*(‖p‖*B)) (2^n*(‖p‖*B)) := by
  have h := hasCIRJointPivotProduct_of_price_bounds hν hr hT hu (cirJointVarianceValue p)
    (cirJointVarianceValue_smooth p) (norm_nonneg p) (cirJointVarianceValue_price_bound p)
    (cirJointVarianceValue_price_continuous p)
  cases dx with
  | false => exact h.1
  | true =>
    exact HasCIRJointPivotProduct.congr hν hT h.2
      (fun t x y hy => (cirJointMultiplier_derivative p t x y hy).symm)

end DufetelleMath.MathematicalFinance
