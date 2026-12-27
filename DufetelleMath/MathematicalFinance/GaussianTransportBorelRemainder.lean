/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.NonlinearGaussianTransportScores
import Foundations.Analysis.IntegratedDensityTaylor

/-! Integrated Taylor remainder for bounded Borel payoffs of nonlinear Gaussian transports. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.MathematicalFinance

/-- A nonlinear terminal Gaussian transport has the bounded Borel price
Taylor bound when its relative scores have the stated L¹ estimates. -/
theorem abs_gaussianTransport_borel_payoff_taylor_remainder_le
    (F : ℝ → ℝ ≃o ℝ) (J : ℝ → ℝ → ℝ) (hF : ∀ t x, HasDerivAt (F t) (J t x) x)
    (hJ : ∀ t x, 0 < J t x)
    {payoff : ℝ → ℝ} (hPay : Measurable payoff) {B M : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B)
    (S T : ℝ → ℝ → ℝ) :
    let p := fun t x => gaussianTransportDensity ((F t).symm x) (J t ((F t).symm x))
    let ν := volume.restrict (Ioc (0 : ℝ) 1)
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      HasDerivAt (fun s => p s x) (p t x*S t x) t ∧
      HasDerivAt (fun s => p s x*S s x) (p t x*T t x) t) →
    (∀ᵐ x : ℝ ∂volume, AbsolutelyContinuousOnInterval (fun t => p t x) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => p t x*S t x) 0 1) →
    Integrable (fun x => p 0 x*S 0 x) volume →
    Measurable (fun z : ℝ × ℝ => p z.1 z.2*T z.1 z.2) →
    (∀ᵐ t ∂ν, Integrable (fun x => p t x*T t x) volume ∧ (∫ x,|p t x*T t x|) ≤ M) →
    |(∫ g,payoff (F 1 g) ∂gaussianReal 0 1)-(∫ g,payoff (F 0 g) ∂gaussianReal 0 1)-
      (∫ x,payoff x*(p 0 x*S 0 x))| ≤ B*M/2 := by
  intro p ν hDeriv hAC hD₀ hEM hBound
  have hPint (t : ℝ) : Integrable (p t) volume := by
    have h := integral_gaussian_terminal_transport (F t) (J t) (hF t) (hJ t) (fun _ => 1)
    have he : (∫ x,p t x) = (1 : ℝ) := by simpa only [p,mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul] using h.symm
    by_contra hn
    rw [integral_undef hn] at he
    exact zero_ne_one he
  have hIntEq (t : ℝ) : (∫ g,payoff (F t g) ∂gaussianReal 0 1) = ∫ x,payoff x*p t x := by
    convert integral_gaussian_terminal_transport (F t) (J t) (hF t) (hJ t) payoff using 1
    simp only [p,mul_comm]
  rw [hIntEq,hIntEq]
  exact Analysis.abs_integral_mul_taylor_remainder_le volume p
    (fun t x => p t x*S t x) (fun t x => p t x*T t x) hPint hPay hB₀ hB
    hDeriv hAC hD₀ hEM hBound

end DufetelleMath.MathematicalFinance
