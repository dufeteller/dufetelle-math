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

/-! # One-sided comparison from an integrable negative part

The upper part of the limiting pairing is not assumed integrable.
See docs/ONE_SIDED_TAIL.md for the analytical application. -/

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Calibration.Comparison.OneSidedTail

/-- Only cross terms between the two laws can contribute a loss. -/
theorem cross_loss {A B C D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) :
    -(A*D+B*C) ≤ (A-B)*(C-D) := by
  nlinarith [mul_nonneg ha hc, mul_nonneg hb hd]

/-- Dominating the negative part suffices for zero limiting energy. -/
theorem zero_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {g F : Ω → ℝ}
    (hi : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hl : ∀ n, ∀ᵐ x ∂μ, -g x ≤ f n x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hp : ∀ᵐ x ∂μ, 0 ≤ F x) (hb : ∀ n, ∫ x, f n x ∂μ ≤ 0) :
    ∀ᵐ x ∂μ, F x = 0 := by
  let u := fun n x => min (f n x) 1
  let v := fun x => min (F x) 1
  have hm (n : ℕ) : Integrable (u n) μ := (hi n).inf (integrable_const _)
  have hc : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
    filter_upwards [ht] with x hx
    exact hx.min tendsto_const_nhds
  have he (n : ℕ) : ∀ᵐ x ∂μ, ‖u n x‖ ≤ |g x|+1 := by
    filter_upwards [hl n] with x hx
    rw [Real.norm_eq_abs, abs_le]
    unfold u
    exact ⟨le_min (by linarith [le_abs_self (g x)]) (by linarith [abs_nonneg (g x)]),
      (min_le_right _ _).trans (by linarith [abs_nonneg (g x)])⟩
  have ht' := tendsto_integral_of_dominated_convergence _
    (fun n => (hm n).aestronglyMeasurable) (hg.abs.add (integrable_const 1)) he hc
  have hle : (∫ x, v x ∂μ) ≤ 0 :=
    le_of_tendsto ht' (Eventually.of_forall fun n =>
      (integral_mono (hm n) (hi n) (fun _ => min_le_left _ _)).trans (hb n))
  have hv : Integrable v μ := by
    refine (integrable_const (1:ℝ)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hm n).1) hc) ?_
    filter_upwards [hp] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ v x from le_min hx zero_le_one)]
    exact min_le_right _ _
  have hn : 0 ≤ᵐ[μ] v := by
    filter_upwards [hp] with x hx
    exact le_min hx zero_le_one
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hv).mp
    (le_antisymm hle (integral_nonneg_of_ae hn))
  filter_upwards [hz] with x hx
  change min (F x) 1 = 0 at hx
  rcases min_choice (F x) 1 with h|h <;> linarith

/-- The lower tilted probability is no larger than the ordinary one.
The first moment is split below and above the threshold. -/
theorem tilted_lower {A B P y : ℝ} (hm : 0 < A+B)
    (hp : 0 ≤ P) (hq : P ≤ 1) (ha : A ≤ y*P) (hb : y*(1-P) ≤ B) :
    A/(A+B) ≤ P := by
  rw [div_le_iff₀ hm]
  linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hq),
    mul_le_mul_of_nonneg_left hb hp]

/-- At the lower end only the ordinary lower tail of the competitor is
needed. The reference law has ordinary and tilted bounds B and D. -/
theorem lower_loss {A B C D : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hle : C ≤ A) :
    -((B+D)*A) ≤ (A-B)*(C-D) := by
  linarith [cross_loss ha hb hc hd, mul_le_mul_of_nonneg_left hle hb]

/-- The upper cap has bounded logarithmic slope. Clipping the lower
singularity to a constant preserves the favorable potential sign. -/
theorem clipped_potential {p d b y C : ℝ} (hp : 0 < p) (hy : 0 < y)
    (hc : 0 ≤ C) (hd : p*d-2*y*b ≤ C*y^2)
    (l : ℝ) (hl : l = 0 ∨ l = -p/y) :
    d*l^2+2*b*l ≤ p*C := by
  rcases hl with h|h
  · rw [h]
    simpa using mul_nonneg hp.le hc
  · rw [h]
    field_simp
    linarith [mul_le_mul_of_nonneg_left hd hp.le]

end LSV.Calibration.Comparison.OneSidedTail
