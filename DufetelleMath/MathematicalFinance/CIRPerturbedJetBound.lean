/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedGeneratorForward
import DufetelleMath.MathematicalFinance.CIRPerturbedSpaceTimeCoefficients

/-! Estimates for compact test functions under measurable perturbations. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {s : ℕ}

local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "U" => (Θ × ℝ)
local notation "D" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × D × D)
local notation "V" => cirJointVarianceValue
local notation "dx" => cirPricePartial
local notation "dy" => cirFactorPartial

/-- Uniform estimate for each jet, retaining the actual values of
the four generator coefficients at the observation point. -/
theorem cirPerturbedJet_bound (v c b y : ℝ) {p q r u w K : ℝ}
    (hp : |p| ≤ K) (hq : |q| ≤ K) (hr : |r| ≤ K) (hu : |u| ≤ K) (hw : |w| ≤ K) :
    ‖v/2*(q-p) + c*r + b*u + y/2*w‖ ≤ (|v|+|c|+|b|+|y|)*K := by
  have he {a z : ℝ} (hz : |z| ≤ K) : |a*z| ≤ |a| * K := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  have he' {a z : ℝ} (hz : |z| ≤ K+K) : |a/2*z| ≤ |a| * K := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ |a|/2)).trans (by linarith)
  rw [Real.norm_eq_abs,add_mul,add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (he' (hw.trans (le_add_of_nonneg_right
    ((abs_nonneg _).trans hw)))))
  refine (abs_add_le _ _).trans (add_le_add ?_ (he hu))
  exact (abs_add_le _ _).trans (add_le_add
    (he' ((abs_sub _ _).trans (add_le_add hq hp))) (he hr))

/-- The state law sees a measurable generator even for factor perturbations
whose extension to zero is only measurable. -/
theorem HasCIRPerturbedCoefficients.generator_measurable
    {ν rate a ξ : ℝ} {c : ℝ → ℝ → ℝ} {w p : U → ℝ} {e : Param} {ρ : Θ → Measure Z}
    (hc : HasCIRPerturbedCoefficients ν rate a ξ c w p (cirFactorDirectionB e.1)
      (cirFactorDirectionE e.1) (V e.2.1) (V e.2.2) ρ) (t : Θ) {φ : Z → ℝ}
    (hφ : IsCIRGeneratorTest φ) :
    AEStronglyMeasurable (cirPerturbedSpatialGenerator ν rate a ξ c w p e t φ) (ρ t) := by
  have h := hc.1 t
  have hp := hφ.price.1.continuous
  have hpp := hφ.price.price.1.continuous
  have hpy := hφ.price.factor.1.continuous
  have hy := hφ.factor.1.continuous
  have hyy := hφ.factor.factor.1.continuous
  exact (((((h.2.2.1.div_const 2).aestronglyMeasurable).mul
    (hpp.sub hp).aestronglyMeasurable).add
      (h.2.2.2.1.aestronglyMeasurable.mul hpy.aestronglyMeasurable)).add
        (h.2.1.aestronglyMeasurable.mul hy.aestronglyMeasurable)).add
          ((h.2.2.2.2.div_const 2).aestronglyMeasurable.mul hyy.aestronglyMeasurable)

end DufetelleMath.MathematicalFinance
