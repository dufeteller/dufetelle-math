/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingWeakMarketJets
import DufetelleMath.MathematicalFinance.CIRStationaryPriceDensityRelativeDerivatives

/-! The horizontal drift, mixed transport and adjoint score for the fixed stationary price law. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Θ : Type*} {n : ℕ} {a₀ a₁ r B ν rate ξ b : ℝ}
  {a ρ : Θ → ℝ → ℝ}

noncomputable def cirMovingMarketDrift (a : Θ → ℝ → ℝ) (b : ℝ) (t : Θ) (x : ℝ) : ℝ :=
  (deriv (a t) x + a t x * (b * cirPriceBandScore 0 x) + a t x) / 2

noncomputable def cirMovingMarketTransport (a ρ : Θ → ℝ → ℝ) (ν rate ξ : ℝ) (t : Θ) (x : ℝ) : ℝ :=
  Real.sqrt (rate/ν) * (ρ t x * Real.sqrt (a t x) * ξ)

noncomputable def cirMovingMarketScore (b : ℝ) (j : ℤ) (x : ℝ) : ℝ :=
  cirPriceBandScore j x - b * cirPriceBandScore 0 x

theorem cirMovingMarketDrift_eq (hb : 1 < b) (t : Θ) (ha : Differentiable ℝ (a t)) (x : ℝ) :
    cirMovingMarketDrift a b t x =
      (deriv (a t * cirStationaryPriceDensity b) x + a t x * cirStationaryPriceDensity b x) /
        (2 * cirStationaryPriceDensity b x) := by
  have hp := (cirStationaryPriceDensity_positive_and_mass hb.le).1 x
  have hq := (contDiff_cirStationaryPriceDensity b).differentiable (by simp)
  rw [cirMovingMarketDrift,((ha x).hasDerivAt.mul (hq x).hasDerivAt).deriv,deriv_cirStationaryPriceDensity_eq hb.le,
    eq_div_iff (mul_pos (by norm_num) hp).ne']
  ring

theorem cirMovingMarketScore_eq (hb : 1 < b) (j : ℤ) (x : ℝ) :
    cirMovingMarketScore b j x =
      deriv (fun z => Real.log (cirPriceBandWeight j z)) x -
        deriv (cirStationaryPriceDensity b) x / cirStationaryPriceDensity b x := by
  rw [cirMovingMarketScore,deriv_cirStationaryPriceDensity_div hb.le,(cirPriceBandWeight_logDeriv j x).1.deriv]
  rfl

end DufetelleMath.MathematicalFinance
