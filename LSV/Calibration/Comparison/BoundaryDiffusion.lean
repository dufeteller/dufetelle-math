/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A vanishing commutator loss at degenerate boundaries

The positive measure dominates the variation of the differentiated tail.
The kernel need only be supported where the variance changes by at most
L times the smoothing radius. See docs/BOUNDARY_DIFFUSION.md. -/

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Calibration.Comparison.BoundaryDiffusion

/-- Scalar estimate valid even at zero variance. -/
theorem local_loss {d ε m g e M L : ℝ} (hd : 0 ≤ d) (he : 0 < ε)
    (hl : 1 ≤ L) (hm : 0 ≤ m) (hg : |g| ≤ m) (hr : |e| ≤ L*ε*m)
    (hb : ε*m ≤ M) :
    (d+ε)*(|g*e| - d/2*g^2) ≤ 2*L^2*M*ε*m := by
  have hn : 0 ≤ L := by linarith
  have hM : 0 ≤ M := (mul_nonneg he.le hm).trans hb
  have hs : |g*e| ≤ m*(L*ε*m) := by
    rw [abs_mul]
    exact mul_le_mul hg hr (abs_nonneg _) hm
  have hu : L^2*(ε*m)^2 ≤ L^2*(M*(ε*m)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg he.le hm]) (sq_nonneg _)
  have hy : d*|g*e| ≤ d^2/2*g^2 + e^2/2 := by
    rw [abs_mul]
    have hp := sq_nonneg (d*|g|-|e|)
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at hp
    linarith only [hp]
  have hh : e^2 ≤ L^2*(ε*m)^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg e) hr 2
    rw [sq_abs] at h
    convert h using 1
    ring
  have ha : ε*|g*e| ≤ L^2*(ε*m)^2 := by
    have h := mul_le_mul_of_nonneg_left hs he.le
    linarith [mul_le_mul_of_nonneg_right (show L ≤ L^2 by nlinarith) (sq_nonneg (ε*m))]
  linarith [show 0 ≤ d*ε*g^2 by positivity, show 0 ≤ L^2*M*ε*m by positivity]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Move the singular denominator from the evaluation point to the
source of the measure, where strict positivity holds almost everywhere. -/
theorem source_loss {d ε g e M L : ℝ} {a k : Ω → ℝ}
    (hd : 0 ≤ d) (he : 0 < ε) (hl : 1 ≤ L)
    (ha : ∀ r, 0 ≤ a r) (hk : ∀ r, 0 ≤ k r)
    (hs : ∀ r, k r ≠ 0 → a r ≤ d+L*ε)
    (hi : Integrable k μ)
    (hw : Integrable (fun r => ε/(a r+ε)*k r) μ)
    (hg : |g| ≤ ∫ r, k r ∂μ) (hr : |e| ≤ L*ε*(∫ r, k r ∂μ))
    (hb : ε*(∫ r, k r ∂μ) ≤ M) :
    |g*e| ≤ d/2*g^2 + 2*L^2*M*(L+1)*(∫ r, ε/(a r+ε)*k r ∂μ) := by
  have hn := integral_nonneg (μ := μ) (f := k) (show 0 ≤ k from hk)
  have hM := (mul_nonneg he.le hn).trans hb
  have h := local_loss hd he hl hn hg hr hb
  have ht : ∀ r, ε*k r ≤ ((d+ε)*(L+1))*(ε/(a r+ε)*k r) := by
    intro r
    by_cases hz : k r = 0
    · simp [hz]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hk r)
    rw [← mul_div_assoc, le_div_iff₀ (add_pos_of_nonneg_of_pos (ha r) he)]
    have hh : a r+ε ≤ (d+ε)*(L+1) := by nlinarith [hs r hz]
    linarith [mul_le_mul_of_nonneg_left hh he.le]
  have hi' := integral_mono (hi.const_mul ε) (hw.const_mul ((d+ε)*(L+1))) ht
  rw [integral_const_mul, integral_const_mul] at hi'
  apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos hd he)
  linarith only [h, mul_le_mul_of_nonneg_left hi' (show 0 ≤ 2*L^2*M by positivity)]

/-- No inverse moment of the variance is needed for the boundary loss. -/
theorem loss_tends_to_zero [IsFiniteMeasure μ] {a : Ω → ℝ} (ha : Measurable a)
    (hp : ∀ᵐ r ∂μ, 0 < a r) {ε : ℕ → ℝ} (he : ∀ n, 0 < ε n)
    (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ r, ε n/(a r+ε n) ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n r => ε n/(a r+ε n)) (f := fun _ => (0:ℝ)) (fun _ => 1)
    (fun n => (measurable_const.div (ha.add measurable_const)).aestronglyMeasurable)
    (integrable_const _) (by
      intro n
      filter_upwards [hp] with r hr
      rw [Real.norm_eq_abs, abs_of_pos (div_pos (he n) (add_pos hr (he n)))]
      exact (div_le_one (add_pos hr (he n))).mpr (by linarith)) (by
      filter_upwards [hp] with r hr
      simpa [Pi.div_def] using ht.div (tendsto_const_nhds (x := a r) |>.add ht) (by simpa using hr.ne'))
  simpa using h

end LSV.Calibration.Comparison.BoundaryDiffusion
