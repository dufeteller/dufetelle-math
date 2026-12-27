/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LogYoung

/-!
# Order preservation and convergence of normalized averages on the price line
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace LogApprox
open Flux (radius radius_pos radius_le radius_limit)
open CIR.Dynamic (Budget)
variable {x y l r a b P K C L Z : ℝ} {n N : ℕ}

variable {q f g : ℝ → ℝ}

variable {Q E : ℝ × ℝ → ℝ} {I : Set ℝ} {τ : Measure ℝ} {z : ℝ × ℝ}

variable {v w : ℝ}


theorem mix_integrable (N : ℕ) (r x : ℝ) (hq : Continuous q) :
    IntegrableOn (fun y => kernel N r (x-y)*q y) (ball r x) :=
  (((kernel_smooth N r).continuous.comp (continuous_const.sub continuous_id)).mul
    hq).continuousOn.integrableOn_compact isCompact_Icc

theorem mix_le (hn : N ≠ 0) (hr : 0 < r) (hq : Continuous q) (hf : Continuous f)
    (hle : ∀ y ∈ ball r x, q y ≤ f y) :
    mix N r q x ≤ mix N r f x := by
  rw [mix_eq hn hr,mix_eq hn hr]
  exact setIntegral_mono_on (mix_integrable _ _ _ hq) (mix_integrable _ _ _ hf)
    measurableSet_Icc fun y hy => mul_le_mul_of_nonneg_left (hle y hy)
      (pow_nonneg (base_range _ _).1 _)

theorem mean_range (hn : N ≠ 0) (hr : 0 < r) (hq : Continuous q)
    (hh : ∀ y ∈ ball r x, q y ∈ Icc a b) :
    mean N r q x ∈ Icc a b := by
  have ha := mix_le (x := x) hn hr (q := fun _ => a) continuous_const hq fun y hy => (hh y hy).1
  have hb := mix_le (x := x) hn hr hq (f := fun _ => b) continuous_const fun y hy => (hh y hy).2
  rw [mix_const,mul_comm] at ha hb
  exact ⟨(le_div_iff₀ (mass_pos hn hr)).mpr ha,(div_le_iff₀ (mass_pos hn hr)).mpr hb⟩

theorem scale_limit (l : ℝ) : Tendsto (scale l) atTop (𝓝 0) := by
  simpa [scale] using! (radius_limit.pow 4).const_mul l

theorem mean_limit (hn : N ≠ 0) (hl : 0 < l) (hq : Continuous q) (x : ℝ) :
    Tendsto (fun n => mean N (scale l n) q x) atTop (𝓝 (q x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d,hd,hh⟩ := Metric.continuousAt_iff.mp (hq.continuousAt (x := x)) (ε/2) (half_pos hε)
  filter_upwards [(scale_limit l).eventually (gt_mem_nhds hd)] with n hn'
  have hg (y : ℝ) (hy : y ∈ ball (scale l n) x) : q y ∈ Icc (q x-ε/2) (q x+ε/2) := by
    have hu := hh (x := y) (by rw [Real.dist_eq]; exact lt_of_le_of_lt (mem_ball.mp hy) hn')
    rw [Real.dist_eq,abs_lt] at hu
    exact ⟨by linarith,by linarith⟩
  have he := mean_range hn (scale_pos hl n) hq hg
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [he.1],by linarith [he.2]⟩

theorem osc_ordered (hg : Continuous g) (hd : ∀ y, HasDerivAt q (g y) y)
    (ha : a ∈ ball r x) (hb : b ∈ ball r x) (hab : a ≤ b) :
    |q b-q a| ≤ ∫ y in ball r x, |g y| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (hg.intervalIntegrable (μ := volume) a b)]
  apply (intervalIntegral.abs_integral_le_integral_abs hab).trans
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_set (hg.abs.continuousOn.integrableOn_compact isCompact_Icc)
    (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall fun _ h => Icc_subset_Icc ha.1 hb.2 h)

theorem osc (hg : Continuous g) (hd : ∀ y, HasDerivAt q (g y) y)
    (ha : a ∈ ball r x) (hb : b ∈ ball r x) :
    |q b-q a| ≤ ∫ y in ball r x, |g y| := by
  rcases le_total a b with h|h
  · exact osc_ordered hg hd ha hb h
  rw [abs_sub_comm]
  exact osc_ordered hg hd hb ha h

end LogApprox
end
end LSV.Calibration.CIR
