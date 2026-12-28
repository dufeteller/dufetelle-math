/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCoefficientJetAlgebra

/-! Classical multiplier jets in the two normalized CIR source formulas. -/

open Filter MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

variable {τ : Measure ℝ} {n : ℕ} {q c : ℕ → ℝ → ℝ → ℝ} {Q C : ℝ}

/-- Coefficient of ∂x in the price channel after dividing by √m and
using the product coordinate √y u. Here m = rate y / ν. -/
noncomputable def cirNormalizedPriceFactor (ν rate a₀ : ℝ) :=
  a₀ / 2 * Real.sqrt (rate / ν)

/-- Price value coefficient for q = Qx/Q and a = a₀ √(rate/ν) / 2. -/
noncomputable def cirPriceSourceValueJet (a : ℝ) (q : ℕ → ℝ → ℝ → ℝ)
    (d : ℕ) (t x : ℝ) :=
  a * (cirConstantCoefficientJet 1 d t x + q d t x)

/-- Covariance value coefficient for c and q = Qx/Q. -/
noncomputable def cirCovarianceSourceValueJet (c q : ℕ → ℝ → ℝ → ℝ)
    (d : ℕ) (t x : ℝ) :=
  c (d+1) t x + cirCoefficientJetProduct c q d t x

theorem cirPriceSourceValueJet_zero (a t x : ℝ) :
    cirPriceSourceValueJet a q 0 t x = a * (1 + q 0 t x) := rfl

theorem cirCovarianceSourceValueJet_zero (t x : ℝ) :
    cirCovarianceSourceValueJet c q 0 t x = c 1 t x + c 0 t x * q 0 t x :=
  congrArg (c 1 t x + ·) (cirCoefficientJetProduct_zero t x)

/-- A uniform derivative budget for the price value term. -/
theorem isCIRBoundedPriceJet_priceValue (a : ℝ) (hq : IsCIRBoundedPriceJet τ q n Q) :
    IsCIRBoundedPriceJet τ (cirPriceSourceValueJet a q) n (|a| * (1+Q)) := by
  have h := ((isCIRBoundedPriceJet_const τ n 1).add hq).const_mul a
  rw [abs_one] at h
  exact h

/-- Only one more price derivative of the covariance coefficient is required. -/
theorem isCIRBoundedPriceJet_covarianceValue (hc : IsCIRBoundedPriceJet τ c (n+1) C)
    (hq : IsCIRBoundedPriceJet τ q n Q) :
    IsCIRBoundedPriceJet τ (cirCovarianceSourceValueJet c q) n (C + (2 : ℝ)^n*(C*Q)) :=
  hc.derivative.add ((hc.truncate (Nat.le_succ n)).mul hq)

/-- The normalized horizontal flux of an arbitrary pair of product coordinates. -/
theorem cirNormalizedPriceSource_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a t x : ℝ) (U V : E) :
    cirConstantCoefficientJet a 0 t x • V + cirPriceSourceValueJet a q 0 t x • U =
      a • (V + (1 + q 0 t x) • U) := by
  rw [smul_add,← mul_smul,cirPriceSourceValueJet_zero]
  rfl

/-- The normalized vertical flux is c times the derivative plus the value
multiplied by cx + c Qx/Q. -/
theorem cirNormalizedCovarianceSource_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t x : ℝ) (U V : E) :
    c 0 t x • V + cirCovarianceSourceValueJet c q 0 t x • U =
      c 0 t x • V + (c 1 t x + c 0 t x * q 0 t x) • U := by
  rw [cirCovarianceSourceValueJet_zero]

end DufetelleMath.MathematicalFinance
