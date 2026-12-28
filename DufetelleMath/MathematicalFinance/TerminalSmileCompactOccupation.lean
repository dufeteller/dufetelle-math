/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.OccupationClosedInterval
import DufetelleMath.MathematicalFinance.TerminalSmileOccupationScores

/-! The terminal-smile occupation estimate under a potential martingale. -/

open MeasureTheory ProbabilityTheory Set
open DufetelleMath.Probability
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- For the log-price, potential martingales for continuous spatial tests
yield the conditional factorial occupation bound for the closed strike
interval. The active rate is dominated by the quadratic variation rate
times the stated clock comparison constant. -/
theorem terminalSmile_compactOccupation_factorial_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ (inferInstance : MeasurableSpace Ω))
    (X R Q : ℝ → Ω → ℝ)
    (hX : Measurable (Function.uncurry X)) (hR : Measurable (Function.uncurry R))
    (hXad : ∀ t, Measurable[ℱ t] (X t)) (hRad : ∀ t, Measurable[ℱ t] (R t))
    (hXC : ∀ w, Continuous (fun t => X t w)) (hRC : ∀ w, Continuous (fun t => R t w))
    (hQC : ∀ w, Continuous (fun t => Q t w))
    (hR₀ : ∀ t w, 0 ≤ R t w) (hQ₀ : ∀ t w, 0 ≤ Q t w)
    {d : ℝ} (hd : 0 ≤ d) (hRates : ∀ t w, R t w ≤ d*Q t w)
    {a b : ℝ} (hab : a ≤ b) (T : ℝ)
    (hPot : ∀ (g : ℝ → ℝ), Continuous g → HasCompactSupport g → (∀ x, 0 ≤ g x) →
      ∃ M : ℝ → Ω → ℝ, Martingale M ℱ μ ∧
        ∀ t ≤ T, (fun w => ∫ u in t..T, Q u w * g (X u w)) =ᵐ[μ]
          (M T-M t)+((fun w => logSpotOccupationPotential g (X t w))-
            (fun w => logSpotOccupationPotential g (X T w)))) :
    let Θ := fun t w => ∫⁻ u in Icc t T,
      ENNReal.ofReal (R u w * (Icc a b).indicator (fun _ : ℝ => (1:ℝ)) (X u w))
    ∀ n : ℕ, ∀ t ≤ T, ∀ s : Set Ω, MeasurableSet[ℱ t] s →
      (∫⁻ w in s, Θ t w ^ n ∂μ) ≤ μ s*(n.factorial:ℝ≥0∞)*(ENNReal.ofReal (2*d*(b-a)))^n := by
  apply lintegral_closedInterval_occupation_pow_le_factorial μ ℱ X R hX hR hXad hRad
    hXC hRC hR₀ hab T (mul_nonneg (by norm_num) hd)
  intro g hg hgS hg₀ t ht s hs
  obtain ⟨M,hM,hEq⟩ := hPot g hg hgS hg₀
  let A := fun t w => ∫ u in t..T, Q u w * g (X u w)
  have hA (v : ℝ) (hv : v ≤ T) : 0 ≤ᵐ[μ] A v :=
    ae_of_all _ fun w => intervalIntegral.integral_nonneg hv (fun u _ => mul_nonneg (hQ₀ u w) (hg₀ _))
  have hBound := logSpotOccupationPotential_tail_firstMoment μ ℱ g hg hgS hg₀
    hM (fun t => (hXad t).mono (ℱ.le t) le_rfl) hA hEq t ht s hs
  have hPoint (w : Ω) : (∫ u in t..T, R u w * g (X u w)) ≤ d*A t w := by
    change (∫ u in t..T, R u w * g (X u w)) ≤ d*∫ u in t..T, Q u w * g (X u w)
    rw [← intervalIntegral.integral_const_mul]
    have hI := ((hRC w).mul (hg.comp (hXC w))).intervalIntegrable (μ := volume) t T
    have hJ := ((continuous_const (y := d)).mul ((hQC w).mul (hg.comp (hXC w)))).intervalIntegrable (μ := volume) t T
    apply intervalIntegral.integral_mono_on ht hI hJ
    intro u _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hRates u w) (hg₀ _)
  calc
    _ ≤ ∫⁻ w in s, ENNReal.ofReal (d*A t w) ∂μ :=
      lintegral_mono fun w => ENNReal.ofReal_le_ofReal (hPoint w)
    _ = ENNReal.ofReal d * ∫⁻ w in s, ENNReal.ofReal (A t w) ∂μ := by
      simp_rw [ENNReal.ofReal_mul hd]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal d * (ENNReal.ofReal (2*∫ x, g x)*μ s) := by
      gcongr
    _ = _ := by rw [← mul_assoc,← ENNReal.ofReal_mul hd]; congr 2; ring


/-- For the reciprocal leverage on the active window, market variance
is dominated by quadratic variation times the squared profile bound. -/
theorem terminalSmile_reciprocal_clock_comparison {r p R : ℝ}
    (hr₁ : r ≤ 1/2) (hp : |p| ≤ r) (hR : 0 ≤ R) :
    R ≤ (1+r)^2*(R*((1+p)⁻¹)^2) := by
  have hp₀ : 0 < 1+p := by linarith only [(abs_le.mp hp).1,hr₁]
  have hs : (1+p)^2 ≤ (1+r)^2 := by
    apply pow_le_pow_left₀ hp₀.le
    linarith only [(abs_le.mp hp).2]
  calc
    _ = (1+p)^2*(R*((1+p)⁻¹)^2) := by
      have h := mul_inv_cancel₀ hp₀.ne'
      calc
        _ = R*((1+p)*(1+p)⁻¹)^2 := by rw [h,one_pow,mul_one]
        _ = _ := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs (mul_nonneg hR (sq_nonneg _))

end DufetelleMath.MathematicalFinance
