/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicTransfer

/-!
# Dyadic corrections that retain only large increments of the logarithm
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


def bump : ℝ → ℝ := entropyScalarBump 0
def core (x : ℝ) := x*bump x
def correct (r x : ℝ) := x-r*core (x/r)
def scale (l : ℝ) (n : ℕ) := l*(radius n)^4
def threshold (l : ℝ) (n : ℕ) := l*radius n

theorem bump_smooth : ContDiff ℝ ∞ bump := (entropyScalarBump 0).contDiff
theorem bump_one (hx : |x| ≤ 1/2) : bump x = 1 :=
  (entropyScalarBump 0).one_of_mem_closedBall (by
    simpa [Metric.mem_closedBall,entropyScalarBump] using hx)
theorem bump_zero (hx : 1 ≤ |x|) : bump x = 0 :=
  (entropyScalarBump 0).zero_of_le_dist (by simpa [entropyScalarBump] using hx)
theorem core_smooth : ContDiff ℝ ∞ core := contDiff_id.mul bump_smooth
theorem correct_smooth (r : ℝ) : ContDiff ℝ ∞ (correct r) :=
  contDiff_id.sub (contDiff_const.mul (core_smooth.comp (contDiff_id.div_const r)))

theorem correct_out (hr : 0 < r) (hx : |x| ≤ r/2) : correct r x = 0 := by
  have hw : |x/r| ≤ 1/2 := by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]; linarith
  rw [correct,core,bump_one hw,mul_one,mul_div_cancel₀ _ hr.ne',sub_self]

theorem correct_error (hr : 0 < r) (x : ℝ) : |x-correct r x| ≤ r := by
  rw [correct,sub_sub_cancel,abs_mul,abs_of_pos hr]
  apply mul_le_of_le_one_right hr.le
  unfold core
  rcases le_total 1 |x/r| with h|h
  · simp [bump_zero h]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ bump (x/r) from (entropyScalarBump _).nonneg)]
  exact (mul_le_of_le_one_left (entropyScalarBump 0).nonneg h).trans (entropyScalarBump 0).le_one

theorem correct_deriv_zero (hr : 0 < r) (hx : |x| < r/2) : deriv (correct r) x = 0 := by
  have he : correct r =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds hx)).mono fun _ hy =>
      correct_out hr hy.le
  exact ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he).deriv

theorem correction_bound : ∃ C ≥ (1:ℝ), ∀ r > (0:ℝ), ∀ x, |deriv (correct r) x| ≤ C := by
  have hc : HasCompactSupport core :=
    (entropyScalarBump 0).hasCompactSupport.mul_left
  obtain ⟨B,hB⟩ := hc.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.mp core_smooth).2.continuous
  refine ⟨1+|B|,le_add_of_nonneg_right (abs_nonneg _),fun r hr x => ?_⟩
  have he := (hasDerivAt_id' x).fun_sub ((((core_smooth.differentiable (by simp))
    (x/r)).hasDerivAt.comp x ((hasDerivAt_id' x).div_const r)).const_mul r)
  have he' : deriv (correct r) x = 1-deriv core (x/r) := by
    refine he.deriv.trans ?_
    field_simp
  rw [he']
  exact (abs_sub _ _).trans (add_le_add (le_of_eq abs_one) ((hB _).trans (le_abs_self _)))

theorem radius_next (n : ℕ) : radius (n+1) = radius n/2 := by
  unfold radius
  rw [pow_succ]
  ring

theorem scale_pos (hl : 0 < l) (n : ℕ) : 0 < scale l n :=
  mul_pos hl (pow_pos (radius_pos _) _)
theorem scale_le (hl : l ∈ Ioc (0:ℝ) 1) (n : ℕ) : scale l n ≤ 1 :=
  (mul_le_of_le_one_left (by positivity) hl.2).trans (pow_le_one₀ (radius_pos _).le (radius_le _))

theorem threshold_pos (hl : 0 < l) (n : ℕ) : 0 < threshold l n := mul_pos hl (radius_pos _)

theorem radius_sums : HasSum radius 2 := by
  simpa only [show (1-1/2:ℝ)⁻¹ = 2 by norm_num] using! (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num : (1:ℝ)/2 < 1))

theorem radius_bound (n : ℕ) : ∑ i ∈ Finset.range n, radius i ≤ 2 :=
  (radius_sums.summable.sum_le_tsum _ (fun i _ => (radius_pos i).le)).trans_eq radius_sums.tsum_eq

end LogApprox
end
end LSV.Calibration.CIR
