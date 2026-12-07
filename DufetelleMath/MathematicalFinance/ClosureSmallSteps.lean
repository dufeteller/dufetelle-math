import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! A common sequence of positive mixing weights and smaller lateral shifts. -/

open Filter
open scoped Topology

namespace DufetelleMath.MathematicalFinance.OneFixingOuterColumns

noncomputable def mixStep (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem mixStep_pos (n : ℕ) : 0 < mixStep n := by
  unfold mixStep
  positivity

theorem mixStep_le_one (n : ℕ) : mixStep n ≤ 1 := by
  unfold mixStep
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

theorem tendsto_mixStep : Tendsto mixStep atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem eventually_square_le {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    ∀ᶠ n in atTop, b * (mixStep n) ^ 2 ≤ mixStep n * c := by
  have hb1 : 0 < b + 1 := by linarith
  filter_upwards [tendsto_mixStep.eventually_lt tendsto_const_nhds (div_pos hc hb1)] with n hn
  have h := (lt_div_iff₀ hb1).mp hn
  have hh : b * mixStep n ≤ c := by linarith [mixStep_pos n]
  nlinarith [mul_le_mul_of_nonneg_left hh (mixStep_pos n).le]

theorem eventually_square_lt_step {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, (mixStep n) ^ 2 < mixStep n * c := by
  filter_upwards [tendsto_mixStep.eventually_lt tendsto_const_nhds hc] with n hn
  nlinarith [mul_lt_mul_of_pos_left hn (mixStep_pos n)]

theorem eventually_square_lt {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, (mixStep n) ^ 2 < c := by
  filter_upwards [eventually_square_lt_step hc] with n hn
  exact hn.trans_le (by simpa using mul_le_mul_of_nonneg_right (mixStep_le_one n) hc.le)

theorem eventually_mix_error_lt {C h ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, C * (mixStep n) ^ 2 + mixStep n * h < ε := by
  have ht : Tendsto (fun n => C * (mixStep n) ^ 2 + mixStep n * h) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (tendsto_mixStep.pow 2)).add
      (tendsto_mixStep.mul tendsto_const_nhds)
  exact ht.eventually_lt tendsto_const_nhds hε

theorem abs_mixed_error_le {a b target t δ : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (h : |a - target| ≤ δ) :
    |((1 - t) * a + t * b) - target| ≤ δ + t * |b - target| := by
  have he : (1 - t) * a + t * b - target = (1 - t) * (a - target) + t * (b - target) := by ring
  have hd : 0 ≤ δ := (abs_nonneg _).trans h
  have hc : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  rw [he]
  refine (abs_add_le ..).trans ?_
  simp only [abs_mul, abs_of_nonneg hc, abs_of_nonneg ht]
  apply add_le_add _ le_rfl
  calc
    _ ≤ (1 - t) * δ := mul_le_mul_of_nonneg_left h hc
    _ ≤ δ := by nlinarith [mul_nonneg ht hd]

end DufetelleMath.MathematicalFinance.OneFixingOuterColumns
