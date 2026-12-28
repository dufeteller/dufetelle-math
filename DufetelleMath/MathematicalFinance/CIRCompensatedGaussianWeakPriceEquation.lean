/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianCurrent
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Compactly tested price equation for the compensated physical marginal. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace DufetelleMath.MathematicalFinance

private theorem compensated_integral_mul_deriv_eq {F φ : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hφ : ContDiff ℝ 1 φ) (hComp : HasCompactSupport φ) :
    (∫ x, F x*deriv φ x) = -(∫ x, deriv F x*φ x) := by
  have h₁ : Integrable (F * deriv φ) :=
    (hF.continuous.mul hφ.continuous_deriv_one).integrable_of_hasCompactSupport hComp.deriv.mul_left
  have h₂ : Integrable (deriv F * φ) :=
    (hF.continuous_deriv_one.mul hφ.continuous).integrable_of_hasCompactSupport hComp.mul_left
  have h₃ : Integrable (F * φ) := (hF.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hComp.mul_left
  exact integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hF.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hφ.differentiable (by norm_num) x).hasDerivAt) h₁ h₂ h₃

/-- The compensated physical marginal satisfies the scalar divergence equation against compact tests. -/
theorem cirGaussianCompensatedPriceDensityAt_weakCurrent {a b t : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hComp : HasCompactSupport φ) :
    (∫ x, deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s x) t*φ x) =
      -(∫ x, cirGaussianCompensatedPriceCurrent a b t x*deriv φ x) := by
  let Q := cirGaussianCompensatedPriceDensityAt a b t
  let J := cirGaussianCompensatedPriceCurrent a b t
  let v := (a*t).toNNReal
  let P := gaussianReal ((v : ℝ)/2) v
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_cirConvolvedStationaryPriceDensity hb P
  have hQ₁ : ContDiff ℝ 1 Q := hQ.of_le (by norm_num)
  have hQ₂ : ContDiff ℝ (1+1) Q := hQ.of_le (by norm_num)
  have hQd : ContDiff ℝ 1 (deriv Q) := hQ₂.deriv'
  have hJ : ContDiff ℝ 1 J := (hQ₁.add hQd).const_smul (a/2)
  have hDeriv (x : ℝ) : deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s x) t = deriv J x :=
    (hasDerivAt_cirGaussianCompensatedPriceDensityAt_current ha hb ht x).2.deriv
  simp_rw [hDeriv]
  exact neg_eq_iff_eq_neg.mp (compensated_integral_mul_deriv_eq hJ hφ hComp).symm

/-- The drift and diffusion of the compensated marginal produce the constant-variance weak forward equation. -/
theorem cirGaussianCompensatedPriceDensityAt_weakHeat {a b t : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (ht : 0 < t)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (1+1) φ) (hComp : HasCompactSupport φ) :
    (∫ x, deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s x) t*φ x) =
      (a/2)*∫ x, cirGaussianCompensatedPriceDensityAt a b t x*(deriv (deriv φ) x-deriv φ x) := by
  let Q := cirGaussianCompensatedPriceDensityAt a b t
  let J := cirGaussianCompensatedPriceCurrent a b t
  let v := (a*t).toNNReal
  let P := gaussianReal ((v : ℝ)/2) v
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_cirConvolvedStationaryPriceDensity hb P
  have hQ₁ : ContDiff ℝ 1 Q := hQ.of_le (by norm_num)
  have hQd : Continuous (deriv Q) := hQ₁.continuous_deriv_one
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφd : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hI₀ : Integrable (fun x => Q x*deriv φ x) :=
    (hQ₁.continuous.mul hφd.continuous).integrable_of_hasCompactSupport hComp.deriv.mul_left
  have hI₁ : Integrable (fun x => deriv Q x*deriv φ x) :=
    (hQd.mul hφd.continuous).integrable_of_hasCompactSupport hComp.deriv.mul_left
  have hI₂ : Integrable (fun x => Q x*deriv (deriv φ) x) :=
    (hQ₁.continuous.mul hφd.continuous_deriv_one).integrable_of_hasCompactSupport hComp.deriv.deriv.mul_left
  have hJ (x : ℝ) : J x*deriv φ x = (a/2)*(Q x*deriv φ x+deriv Q x*deriv φ x) := by
    change (a/2)*(Q x+deriv Q x)*deriv φ x = _
    ring
  have hR (x : ℝ) : Q x*(deriv (deriv φ) x-deriv φ x) = Q x*deriv (deriv φ) x-Q x*deriv φ x := by ring
  have hParts := compensated_integral_mul_deriv_eq hQ₁ hφd hComp.deriv
  rw [cirGaussianCompensatedPriceDensityAt_weakCurrent ha hb ht hφ₁ hComp]
  change -(∫ x, J x*deriv φ x) = (a/2)*∫ x, Q x*(deriv (deriv φ) x-deriv φ x)
  simp_rw [hJ,hR]
  rw [integral_const_mul,integral_add hI₀ hI₁,integral_sub hI₂ hI₀,hParts]
  ring

end DufetelleMath.MathematicalFinance
