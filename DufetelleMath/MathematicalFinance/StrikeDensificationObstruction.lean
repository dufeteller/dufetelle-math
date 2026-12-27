/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PutButterfly
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! Convexity at three nearby strikes bounds the radius for independent
relative put-speed shocks. -/

open MeasureTheory Set
open scoped Interval ENNReal NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Symmetric butterfly, in units of price, equals a triangular payoff. -/
theorem symmetric_put_butterfly_payoff (K x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    putPayoff (K-δ) x-2*putPayoff K x+putPayoff (K+δ) x = max (δ-|x-K|) 0 := by
  have hL : K-δ < K := by linarith
  have hR : K < K+δ := by linarith
  have h := putButterfly_eq_hat hL hR x
  unfold putButterfly at h
  rw [add_sub_cancel_left,sub_sub_cancel] at h
  have hB : putPayoff (K-δ) x-2*putPayoff K x+putPayoff (K+δ) x =
      δ*(if x ≤ K-δ then 0 else if x ≤ K then (x-(K-δ))/δ else if x ≤ K+δ then (K+δ-x)/δ else 0) := by
    field_simp [hδ.ne'] at h ⊢
    linarith only [h]
  rw [hB]
  split_ifs with h₁ h₂ h₃
  · rw [mul_zero,abs_of_nonpos (by linarith),max_eq_right (by linarith)]
  · rw [abs_of_nonpos (by linarith),max_eq_left (by linarith)]
    field_simp [hδ.ne']
    ring
  · rw [abs_of_nonneg (by linarith),max_eq_left (by linarith)]
    field_simp [hδ.ne']
    ring
  · rw [mul_zero,abs_of_nonneg (by linarith),max_eq_right (by linarith)]

/-- The area under the symmetric butterfly is exactly the square of the
strike spacing. -/
theorem integral_symmetric_put_butterfly_tent (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∫ x in (K-δ)..(K+δ), max (δ-|x-K|) 0) = δ^2 := by
  let f := fun x : ℝ => max (δ-|x-K|) 0
  have hC : Continuous f := by dsimp only [f]; fun_prop
  have hInt₁ := hC.intervalIntegrable (μ := volume) (K-δ) K
  have hInt₂ := hC.intervalIntegrable (μ := volume) K (K+δ)
  have h₁ : ∫ x in (K-δ)..K, f x = ∫ x in (K-δ)..K, x+(δ-K) := by
    apply intervalIntegral.integral_congr
    have hab : K-δ ≤ K := by linarith
    rw [uIcc_of_le hab]
    intro x hx
    dsimp only [f]
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2),max_eq_left (by linarith only [hx.1])]
    ring
  have h₂ : ∫ x in K..(K+δ), f x = ∫ x in K..(K+δ), (K+δ)-x := by
    apply intervalIntegral.integral_congr
    have hab : K ≤ K+δ := by linarith
    rw [uIcc_of_le hab]
    intro x hx
    dsimp only [f]
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1),max_eq_left (by linarith only [hx.2])]
    ring
  have hId : Continuous (fun x : ℝ => x) := continuous_id
  change (∫ x in (K-δ)..(K+δ), f x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt₁ hInt₂,h₁,h₂,
    intervalIntegral.integral_add (hId.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hId.intervalIntegrable _ _),integral_id,integral_id,
    intervalIntegral.integral_const,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- A density bound gives the corresponding curvature bound for a
symmetric put butterfly. -/
theorem integral_symmetric_put_butterfly_density_le (p : ℝ → ℝ) (K : ℝ) {δ M : ℝ}
    (hδ : 0 < δ) (hp : IntervalIntegrable
      (fun x => max (δ-|x-K|) 0*p x) volume (K-δ) (K+δ))
    (hM : ∀ x ∈ Icc (K-δ) (K+δ), p x ≤ M) :
    (∫ x in (K-δ)..(K+δ), max (δ-|x-K|) 0*p x) ≤ M*δ^2 := by
  have hC : Continuous (fun x : ℝ => max (δ-|x-K|) 0) := by fun_prop
  calc
    _ ≤ ∫ x in (K-δ)..(K+δ), M*max (δ-|x-K|) 0 := by
      apply intervalIntegral.integral_mono_on (by linarith) hp
        ((hC.intervalIntegrable _ _).const_mul M)
      intro x hx
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM x hx) (le_max_right _ _)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_symmetric_put_butterfly_tent K hδ]

/-- The curvature bound applies directly to the reference law when it has
a density with a ceiling on the three-strike band. -/
theorem symmetric_put_butterfly_of_density (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : Integrable (id : ℝ → ℝ) μ) (p : ℝ → ℝ≥0) (hp : Measurable p)
    (hLaw : μ = volume.withDensity (fun x => (p x:ℝ≥0∞))) (K : ℝ) {δ M : ℝ}
    (hδ : 0 < δ) (hM : ∀ x ∈ Icc (K-δ) (K+δ), (p x:ℝ) ≤ M) :
    (∫ x, putPayoff (K-δ) x ∂μ)-2*(∫ x, putPayoff K x ∂μ)+
      (∫ x, putPayoff (K+δ) x ∂μ) ≤ M*δ^2 := by
  let f := fun x : ℝ => max (δ-|x-K|) 0*(p x:ℝ)
  have hab : K-δ ≤ K+δ := by linarith
  have hi (x : ℝ) : Integrable (putPayoff x) μ := integrable_putPayoff hμ x
  have hPrice : (∫ x, putPayoff (K-δ) x ∂μ)-2*(∫ x, putPayoff K x ∂μ)+
      (∫ x, putPayoff (K+δ) x ∂μ) = ∫ x, max (δ-|x-K|) 0 ∂μ := by
    simp_rw [← symmetric_put_butterfly_payoff K _ hδ]
    rw [← integral_const_mul,← integral_sub (hi (K-δ)) ((hi K).const_mul 2)]
    simpa only [Pi.sub_apply] using
      (integral_add ((hi (K-δ)).sub ((hi K).const_mul 2)) (hi (K+δ))).symm
  have hμv : μ = volume.withDensity (fun x => (p x:ℝ≥0∞)) := hLaw
  rw [hPrice,hμv,integral_withDensity_eq_integral_smul hp]
  have hSet : (∫ x, p x • max (δ-|x-K|) 0) = ∫ x in (K-δ)..(K+δ), f x := by
    rw [intervalIntegral.integral_of_le hab,← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Ioc (K-δ) (K+δ)
    · rw [indicator_of_mem hx]
      exact mul_comm _ _
    · rw [indicator_of_notMem hx]
      have hAbs : δ ≤ |x-K| := by
        by_contra! h
        obtain ⟨hl,hr⟩ := abs_lt.mp h
        exact hx ⟨by linarith,by linarith⟩
      change p x • max (δ-|x-K|) 0 = 0
      rw [max_eq_right (sub_nonpos.mpr hAbs),smul_zero]
  rw [hSet]
  have hI : IntervalIntegrable f volume (K-δ) (K+δ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hFinite : volume (Ioc (K-δ) (K+δ)) ≠ ∞ := by simp
    refine (integrableOn_const (C := δ*M) hFinite).mono' (by dsimp only [f]; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    dsimp only [f]
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (max_le (by have := abs_nonneg (x-K); linarith) hδ.le)
      (hM x ⟨hx.1.le,hx.2⟩) (p x).2 hδ.le
  exact integral_symmetric_put_butterfly_density_le (fun x => (p x:ℝ)) K hδ hI hM

/-- If all positive relative shocks strictly below (r) remain feasible,
the radius is bounded by the initial butterfly curvature divided by twice
the central premium increment. -/
theorem strikeDensification_radius_le {r L P R D M δ : ℝ} (hD : 0 < D) (hM : 0 ≤ M)
    (hCurv : L-2*P+R ≤ M*δ^2)
    (hFeasible : ∀ ε, 0 < ε → ε < r → 0 ≤ L-2*(P+ε*D)+R) :
    r ≤ M*δ^2/(2*D) := by
  by_contra! h
  let ε := (r+M*δ^2/(2*D))/2
  have hB : 0 ≤ M*δ^2/(2*D) := by positivity
  have hR : 0 < r := hB.trans_lt h
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεr : ε < r := by dsimp only [ε]; linarith only [h]
  have hεB : M*δ^2/(2*D) < ε := by dsimp only [ε]; linarith only [h]
  have hContra := (div_lt_iff₀ (by positivity : 0 < 2*D)).mp hεB
  nlinarith only [hCurv,hFeasible ε hε hεr,hContra]

/-- Realizability by probability laws implies the radius bound independently
of the dynamics producing the final marginal. -/
theorem strikeDensification_radius_le_of_market_feasible {I : Type*}
    (market : OneFixingMarket I) {K δ r L P R D M : ℝ} (hδ : 0 < δ)
    (hD : 0 < D) (hM : 0 ≤ M) (hCurv : L-2*P+R ≤ M*δ^2)
    (hFeasible : ∀ ε, 0 < ε → ε < r → ∃ μ : market.Law,
      market.putPrice μ (K-δ) = L ∧ market.putPrice μ K = P+ε*D ∧
        market.putPrice μ (K+δ) = R) :
    r ≤ M*δ^2/(2*D) := by
  apply strikeDensification_radius_le hD hM hCurv
  intro ε hε hεr
  obtain ⟨μ,hL,hP,hR⟩ := hFeasible ε hε hεr
  have h := putPrice_slope_difference_nonneg market μ
    (by linarith : K-δ < K) (by linarith : K < K+δ)
  rw [hL,hP,hR,add_sub_cancel_left,sub_sub_cancel,← sub_div] at h
  rw [le_div_iff₀ hδ,zero_mul] at h
  linarith only [h]

end DufetelleMath.MathematicalFinance
