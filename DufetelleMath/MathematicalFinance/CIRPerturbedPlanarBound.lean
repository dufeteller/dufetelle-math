/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedPlanarField
import DufetelleMath.MathematicalFinance.CIRPerturbedJetBound

/-! Compact spatial tests have a uniform generator bound without imposing
any pointwise bound on the factor. -/
open LSV MeasureTheory Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis
attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {T : ℝ} {k : ℕ} (hT : 0 ≤ T) (ν rate a ξ : ℝ)
    {c : ℝ → ℝ → ℝ} {w p : Icc (0 : ℝ) T × ℝ → ℝ}
local notation "Θ" => Icc (0 : ℝ) T
local notation "State" => (ℝ × ℝ)
local notation "Dir" => (cirJointVarianceDirections T k : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)

private theorem jet_sum_bound (v c b y p q r u j : ℝ) :
    ‖v/2*(q-p) + c*r + b*u + y/2*j‖ ≤
      cirGeneratorEnvelope v c b y * (|p|+|q|+|r|+|u|+|j|) := by
  refine cirPerturbedJet_bound v c b y ?_ ?_ ?_ ?_ ?_ <;>
    linarith only [abs_nonneg p,abs_nonneg q,abs_nonneg r,abs_nonneg u,abs_nonneg j]

theorem cirPerturbedPlanarField_generator_bound (e : Param) (h : IsCIRPerturbedFieldData c w p)
    {φ : State → ℝ} (hf : IsCIRGeneratorTest φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖(cirPerturbedPlanarField hT ν rate a ξ e h).generator φ z‖ ≤ K := by
  obtain ⟨B,hB,hg⟩ := exists_cirPerturbedEnvelopeGrowth ν rate a ξ e h.1 h.2.1 h.2.2
  let J := fun z : State => |cirPricePartial φ z| + |cirPricePartial (cirPricePartial φ) z| +
    |cirFactorPartial (cirPricePartial φ) z| + |cirFactorPartial φ z| +
    |cirFactorPartial (cirFactorPartial φ) z|
  have hJ : Continuous J := (((hf.price.1.continuous.abs.add hf.price.price.1.continuous.abs).add
    hf.price.factor.1.continuous.abs).add hf.factor.1.continuous.abs).add
      hf.factor.factor.1.continuous.abs
  have hc : HasCompactSupport J :=
    (((hf.price.2.abs.add hf.price.price.2.abs).add hf.price.factor.2.abs).add
      hf.factor.2.abs).add hf.factor.factor.2.abs
  let W := fun z : State => B*(1+|z.2|)
  have hh : Continuous W := continuous_const.mul (continuous_const.add continuous_snd.abs)
  obtain ⟨K,hK⟩ := (hc.mul_left (f := W)).exists_bound_of_continuous (hh.mul hJ)
  refine ⟨K,(norm_nonneg _).trans (hK 0),?_⟩
  rintro ⟨t,z⟩
  rw [cirPerturbedPlanarField_generator]
  have hj : 0 ≤ J z := by unfold J; positivity
  have hs : W z * J z ≤ K := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,Pi.mul_apply] using hK z)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hg (clampTimeInterval hT t) z) hj).trans hs)
  exact jet_sum_bound _ _ _ _ _ _ _ _ _

end DufetelleMath.MathematicalFinance
