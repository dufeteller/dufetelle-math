/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ComplexPriceCauchy

/-! Uniform complex discs for real analytic prices restricted to real lines. -/

open Metric
open scoped ENNReal NNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A common closed-disc bound for complex extensions of the real directional prices.
The first coefficient is the real Fréchet derivative evaluated in that direction. -/
def HasAnalyticPriceDiscs (f : E → ℝ) (x : E) (r : ℝ≥0) (P : ℝ) : Prop :=
  ∀ v : E, ‖v‖ ≤ 1 → ∃ F : ℂ → ℂ,
    DiffContOnCl ℂ F (ball 0 r) ∧
    (∀ z ∈ closedBall (0 : ℂ) r, ‖F z‖ ≤ P) ∧
    (∀ t : ℝ, |t| ≤ (r : ℝ) → F t = ↑(f (x + t • v))) ∧
    deriv F 0 = ↑(fderiv ℝ f x v)

private noncomputable def priceLineSeries (p : FormalMultilinearSeries ℝ E ℝ) (v : E) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => ↑(p n (fun _ => v)))

private theorem priceLineSeries_norm_le (p : FormalMultilinearSeries ℝ E ℝ)
    {v : E} (hv : ‖v‖ ≤ 1) (n : ℕ) :
    ‖priceLineSeries p v n‖ ≤ ‖p n‖ := by
  rw [priceLineSeries, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]
  exact (p n).unit_le_opNorm (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun _ => hv)

private theorem priceLineSeries_sum_ofReal (p : FormalMultilinearSeries ℝ E ℝ)
    (v : E) (t : ℝ) :
    (priceLineSeries p v).sum t = ↑(p.sum (t • v)) := by
  unfold FormalMultilinearSeries.sum
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [priceLineSeries, FormalMultilinearSeries.ofScalars_apply_eq,
    (p n).map_smul_univ (fun _ => t) (fun _ => v)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]

private theorem priceLineSeries_sum_bound (p : FormalMultilinearSeries ℝ E ℝ)
    {v : E} (hv : ‖v‖ ≤ 1) {r : ℝ≥0} (hr : ↑r < p.radius)
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) :
    ‖(priceLineSeries p v).sum z‖ ≤ ∑' n, ‖p n‖ * (r : ℝ)^n := by
  rw [mem_closedBall, dist_zero_right] at hz
  let q := priceLineSeries p v
  have h (n : ℕ) : ‖q n (fun _ => z)‖ ≤ ‖p n‖ * (r : ℝ)^n := by
    refine ((q n).le_opNorm_mul_pow_of_le (pi_norm_le_iff_of_nonneg r.coe_nonneg |>.mpr
      fun _ => hz)).trans ?_
    exact mul_le_mul_of_nonneg_right (priceLineSeries_norm_le p hv n) (pow_nonneg r.coe_nonneg _)
  have hs := p.summable_norm_mul_pow hr
  have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hs
  exact (norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum h hs)

/-- Real analyticity provides a single disc radius and price bound for all directions
in the closed unit ball, even when that ball is not compact. -/
theorem exists_analyticPriceDiscs {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) :
    ∃ r : ℝ≥0, ∃ P : ℝ, 0 < r ∧ 0 ≤ P ∧ HasAnalyticPriceDiscs f x r P := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨r, hr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hrp := hrR.trans_le hp.r_le
  refine ⟨r, ∑' n, ‖p n‖ * (r : ℝ)^n, ENNReal.coe_pos.mp hr,
    tsum_nonneg (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg r.coe_nonneg _)), ?_⟩
  intro v hv
  let q := priceLineSeries p v
  have hrad : p.radius ≤ q.radius :=
    FormalMultilinearSeries.radius_le_of_le (priceLineSeries_norm_le p hv)
  have hq := q.hasFPowerSeriesOnBall (hr.trans (hrp.trans_le hrad))
  refine ⟨q.sum, ?_, priceLineSeries_sum_bound p hv hrp, ?_, ?_⟩
  · apply hq.analyticOnNhd.differentiableOn.diffContOnCl_ball
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    refine mem_eball_zero_iff.mpr (lt_of_le_of_lt ?_ (hrp.trans_le hrad))
    rwa [enorm_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
  · intro t ht
    have htv : t • v ∈ eball (0 : E) R := by
      refine mem_eball_zero_iff.mpr (lt_of_le_of_lt ?_ hrR)
      rw [enorm_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) hv).trans ht
    rw [hp.sum htv]
    exact priceLineSeries_sum_ofReal p v t
  · rw [hq.hasFPowerSeriesAt.deriv, hp.hasFPowerSeriesAt.fderiv_eq]
    unfold q priceLineSeries
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, one_pow, mul_one]
    rfl

/-- The uniform complex price bound gives the stated error on the
closed half-ball in the original real market norm. -/
theorem HasAnalyticPriceDiscs.remainder {f : E → ℝ} {x : E} {r : ℝ≥0} {P : ℝ}
    (hd : HasAnalyticPriceDiscs f x r P) (hr : 0 < r) (hP : 0 ≤ P)
    {h : E} (hh : ‖h‖ ≤ (r:ℝ)/2) :
    |f (x+h) - f x - fderiv ℝ f x h| ≤ 2*P*‖h‖^2/(r:ℝ)^2 := by
  by_cases h₀ : h = 0
  · simp [h₀]
  let v : E := ‖h‖⁻¹ • h
  have hv : ‖v‖ = 1 := by
    rw [show ‖v‖ = ‖h‖⁻¹ * ‖h‖ by simp [v,norm_smul],inv_mul_cancel₀ (norm_ne_zero_iff.mpr h₀)]
  have he : ‖h‖ • v = h := smul_inv_smul₀ (norm_ne_zero_iff.mpr h₀) h
  obtain ⟨F,hF,hb,hf,hder⟩ := hd v hv.le
  have hz : ‖(↑‖h‖ : ℂ)‖ = ‖h‖ := by simp
  have hzero : F 0 = ↑(f x) := by simpa using hf 0 (by simp)
  have hat : F (↑‖h‖) = ↑(f (x+h)) := by
    rw [hf ‖h‖ (by rw [abs_norm]; exact hh.trans (half_le_self r.coe_nonneg)),he]
  have hlin : deriv F 0 * ↑‖h‖ = ↑(fderiv ℝ f x h) := by
    rw [hder,mul_comm,← Complex.ofReal_mul,← smul_eq_mul,← map_smul,he]
  have hc := norm_cauchy_linear_remainder_le_halfDisc F hr hP hF
    (fun z hz' => hb z (sphere_subset_closedBall hz')) (hz.trans_le hh)
  rw [hat,hzero,hlin,← Complex.ofReal_sub,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,hz] at hc
  exact hc

end DufetelleMath.Analysis
