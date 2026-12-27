/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Scalar smoothing strictly inside an open interval

The radius is chosen once for a compact set of centers. The kernel
estimates also apply to functions extended by zero off the interval.
-/

open MeasureTheory Set Real Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV.Interval.FactorKernel
noncomputable section

abbrev Bump := ContDiffBump (0 : ℝ)
def kernel (b : Bump) := b.normed volume
def average (b : Bump) (u : ℝ → ℝ) (y : ℝ) := ∫ a, u a * kernel b (y-a)

theorem smooth (b : Bump) : ContDiff ℝ ∞ (kernel b) := b.contDiff_normed
theorem compact (b : Bump) : HasCompactSupport (kernel b) := b.hasCompactSupport_normed
theorem positive (b : Bump) (x : ℝ) : 0 ≤ kernel b x := b.nonneg_normed x
theorem mass (b : Bump) (y : ℝ) : (∫ a, kernel b (y-a)) = 1 :=
  (integral_sub_left_eq_self _ _ y).trans b.integral_normed

theorem near (b : Bump) {a y : ℝ} (h : kernel b (y-a) ≠ 0) : dist y a < b.rOut := by
  have he : y-a ∈ Function.support (b.normed volume) := h
  rwa [b.support_normed_eq,Metric.mem_ball,dist_zero_right,← dist_eq_norm] at he

theorem sequence {K I : Set ℝ} (hk : IsCompact K) (hi : IsOpen I) (hs : K ⊆ I) :
    ∃ B : ℕ → Bump, Tendsto (fun n => (B n).rOut) atTop (𝓝 0) ∧
      ∀ n, ∀ a ∈ K, tsupport (fun y => kernel (B n) (y-a)) ⊆ I := by
  obtain ⟨δ,hδ,hh⟩ := hk.exists_thickening_subset_open hi hs
  let r (n : ℕ) := (δ/2) * (1/((n:ℝ)+1))
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let B (n : ℕ) : Bump := ⟨r n / 2,r n,half_pos (hr n),half_lt_self (hr n)⟩
  refine ⟨B,?_,fun n a ha => ?_⟩
  · simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ/2)
  have he : (B n).rOut < δ := by
    refine lt_of_le_of_lt (b := δ/2) ?_ (half_lt_self hδ)
    exact mul_le_of_le_one_right (half_pos hδ).le
      ((div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr (by simp))
  have hsub : tsupport (fun y => kernel (B n) (y-a)) ⊆ Metric.closedBall a (B n).rOut :=
    closure_minimal (fun _ hx => Metric.mem_closedBall.mpr (near (B n) hx).le)
      Metric.isClosed_closedBall
  exact fun y hy => hh (Metric.mem_thickening_iff.mpr ⟨a,ha,
    (Metric.mem_closedBall.mp (hsub hy)).trans_lt he⟩)

theorem estimate (b : Bump) (u : ℝ → ℝ) (y M : ℝ)
    (hu : ∀ a, dist y a < b.rOut → ‖u a‖ ≤ M) :
    ‖average b u y‖ ≤ M := by
  have hi : Integrable (fun a => kernel b (y-a)) volume :=
    (b.integrable_normed (μ := volume)).comp_sub_left y
  have he : (∫ a, M * kernel b (y-a)) = M := by rw [integral_const_mul,mass,mul_one]
  refine le_trans (norm_integral_le_of_norm_le (hi.const_mul M) ?_) he.le
  refine ae_of_all _ fun a => ?_
  by_cases ha : kernel b (y-a) = 0
  · simp [ha]
  rw [norm_mul,Real.norm_of_nonneg (positive b _)]
  exact mul_le_mul_of_nonneg_right (hu _ (near b ha)) (positive b _)

theorem convergence {B : ℕ → Bump} (hb : Tendsto (fun n => (B n).rOut) atTop (𝓝 0))
    {u : ℝ → ℝ} (hc : Continuous u) (hs : HasCompactSupport u) (y : ℝ) :
    Tendsto (fun n => average (B n) u y) atTop (𝓝 (u y)) := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := y)) (ε/2) (half_pos hε)
  filter_upwards [hb.eventually (gt_mem_nhds hδ)] with n hn
  have hi : Integrable (fun a => kernel (B n) (y-a)) volume :=
    ((B n).integrable_normed (μ := volume)).comp_sub_left y
  have h := estimate (B n) (fun a => u a - u y) y (ε/2) fun a ha => by
    rw [← dist_eq_norm]
    exact (hh (show dist a y < δ by rw [dist_comm]; exact ha.trans hn)).le
  simp only [average,sub_mul] at h
  rw [integral_sub (hi.bdd_mul hc.aestronglyMeasurable (ae_of_all _ hM))
    (hi.const_mul (u y)),integral_const_mul,mass,mul_one] at h
  rw [dist_eq_norm]
  exact h.trans_lt (half_lt_self hε)

end
end LSV.Interval.FactorKernel
