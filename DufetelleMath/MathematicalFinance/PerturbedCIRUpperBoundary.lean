/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.StoppedFirstMomentExit
import DufetelleMath.MathematicalFinance.PerturbedCIRBoundary

/-! A discounted linear test for upper exits of the perturbed CIR factor. -/

open Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A bounded drift perturbation gives the affine upper bound with the same perturbation radius. -/
theorem perturbedCIR_drift_upper {κ θ y eb ε : ℝ} (hκ : 0 ≤ κ) (hy : 0 ≤ y)
    (hb : |eb| ≤ ε) : κ*(θ-y)+(1+y)*eb ≤ κ*θ+ε*(1+y) := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (by linarith : 0 ≤ 1+y)
  have hk := mul_nonneg hκ hy
  linarith only [h,hk]

/-- With `b ≤ B (1+y)`, the time-plus-generator drift of the discounted
first-moment test is nonpositive. -/
theorem cirBoundary_exponentiallyWeighted_firstMoment
    {B t y b q : ℝ} (hb : b ≤ B*(1+y)) :
    deriv (fun s : ℝ => Real.exp (-B*s)*(1+y)) t +
      b*deriv (fun z : ℝ => Real.exp (-B*t)*(1+z)) y +
      q/2*deriv (deriv (fun z : ℝ => Real.exp (-B*t)*(1+z))) y ≤ 0 := by
  let K := Real.exp (-B*t)
  have hTime : HasDerivAt (fun s : ℝ => Real.exp (-B*s)*(1+y)) (K*(-B)*(1+y)) t := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id t).const_mul (-B)).exp.mul_const (1+y))
  have hSpace (z : ℝ) : HasDerivAt (fun w : ℝ => K*(1+w)) K z := by
    simpa only [id_eq,mul_one] using (((hasDerivAt_id z).const_add 1).const_mul K)
  rw [hTime.deriv]
  change K*(-B)*(1+y) + b*deriv (fun z : ℝ => K*(1+z)) y + q/2*deriv (deriv (fun z : ℝ => K*(1+z))) y ≤ 0
  simp only [funext fun z => (hSpace z).deriv,deriv_const,mul_zero,add_zero]
  have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ K from Real.exp_nonneg _)
  nlinarith only [h]

/-- A finite time horizon restores the undiscounted first moment with
factor `exp(B T)`. A common stopped test bound then excludes upper exits
as the localization levels tend to infinity. -/
theorem cirBoundary_no_upper_exit_of_discounted_tests
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Y τ : ℕ → Ω → ℝ) (L : ℕ → ℝ) {B T C : ℝ} (hB : 0 ≤ B)
    (hLim : Tendsto L atTop atTop) (hτ : ∀ n, ∀ᵐ x ∂μ, τ n x ≤ T)
    (hY : ∀ n, 0 ≤ᵐ[μ] Y n) (hYM : ∀ n, AEStronglyMeasurable (Y n) μ)
    (hI : ∀ n, Integrable (fun x => Real.exp (-B*τ n x)*(1+Y n x)) μ)
    (hC : ∀ n, (∫ x, Real.exp (-B*τ n x)*(1+Y n x) ∂μ) ≤ C)
    (E : Set Ω) (hExit : ∀ᶠ n in atTop, ∀ᵐ x ∂μ.restrict E, L n ≤ Y n x) : μ E = 0 := by
  let K := Real.exp (B*T)
  have hDom (n : ℕ) : ∀ᵐ x ∂μ, Y n x ≤ K*(Real.exp (-B*τ n x)*(1+Y n x)) := by
    filter_upwards [hτ n,hY n] with x ht hy
    have hExp : 1 ≤ Real.exp (B*T+-B*τ n x) := Real.one_le_exp
      (by nlinarith only [mul_le_mul_of_nonneg_left ht hB])
    change Y n x ≤ Real.exp (B*T)*(Real.exp (-B*τ n x)*(1+Y n x))
    rw [← mul_assoc,← Real.exp_add]
    have hy' : 0 ≤ Y n x := hy
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (add_nonneg zero_le_one hy') hExp)
  have hF (n : ℕ) : Integrable (Y n) μ := ((hI n).const_mul K).mono' (hYM n) (by
    filter_upwards [hDom n,hY n] with x hx hy
    rwa [Real.norm_of_nonneg hy])
  refine DufetelleMath.Probability.measure_eq_zero_of_stopped_firstMoment μ Y L (C := K*C)
    hLim hY hF (fun n => ?_) E hExit
  exact (integral_mono_ae (hF n) ((hI n).const_mul K) (hDom n)).trans (by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC n) (Real.exp_nonneg _))

end DufetelleMath.MathematicalFinance
