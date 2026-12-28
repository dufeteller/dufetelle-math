/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.SemiStaticHedge

/-! Lipschitz strike sensitivity for an integrable vector score. -/

open Filter MeasureTheory
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The scored put row is the expectation of the put payoff times the
vector score that represents all calibration directions. -/
noncomputable def scoredPutStrikeRow (spot : Ω → ℝ) (score : Ω → E) (strike : ℝ) : E :=
  ∫ ω, putPayoff strike (spot ω) • score ω ∂μ

omit [CompleteSpace E] in
private theorem scoredPutStrikeRow_integrable {spot : Ω → ℝ} {score : Ω → E}
    (hs : Measurable spot) (hspot : ∀ᵐ ω ∂μ, 0 ≤ spot ω) (hscore : Integrable score μ) (k : ℝ) :
    Integrable (fun ω => putPayoff k (spot ω) • score ω) μ := by
  have hput : Measurable (fun ω => putPayoff k (spot ω)) := (measurable_const.sub hs).max measurable_const
  apply (hscore.norm.const_mul |k|).mono' (hput.aestronglyMeasurable.smul hscore.aestronglyMeasurable)
  filter_upwards [hspot] with ω hω
  change ‖putPayoff k (spot ω) • score ω‖ ≤ |k| * ‖score ω‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact max_le ((sub_le_self k hω).trans (le_abs_self k)) (abs_nonneg k)

/-- The difference of scored put prices has the expected score norm times
the distance in strike as a bound, uniformly in the chosen strike window. -/
theorem norm_scoredPutStrikeRow_sub_le {spot : Ω → ℝ} {score : Ω → E}
    (hs : Measurable spot) (hspot : ∀ᵐ ω ∂μ, 0 ≤ spot ω) (hscore : Integrable score μ) (k l : ℝ) :
    ‖scoredPutStrikeRow (μ := μ) spot score k-scoredPutStrikeRow (μ := μ) spot score l‖ ≤
      |k-l| * (∫ ω, ‖score ω‖ ∂μ) := by
  unfold scoredPutStrikeRow
  rw [← integral_sub (scoredPutStrikeRow_integrable hs hspot hscore k)
    (scoredPutStrikeRow_integrable hs hspot hscore l),← integral_const_mul]
  apply norm_integral_le_of_norm_le (hscore.norm.const_mul |k-l|)
  refine ae_of_all _ fun ω => ?_
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change |max (k-spot ω) 0-max (l-spot ω) 0| ≤ |k-l|
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  congr 1
  ring

/-- The scored row is continuous in the quoted strike. -/
theorem continuous_scoredPutStrikeRow {spot : Ω → ℝ} {score : Ω → E}
    (hs : Measurable spot) (hspot : ∀ᵐ ω ∂μ, 0 ≤ spot ω) (hscore : Integrable score μ) :
    Continuous (scoredPutStrikeRow (μ := μ) spot score) := by
  let C : ℝ≥0 := ⟨(∫ ω, ‖score ω‖ ∂μ),integral_nonneg (fun ω => norm_nonneg (score ω))⟩
  have hLip : LipschitzWith C (scoredPutStrikeRow (μ := μ) spot score) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro k l
    rw [dist_eq_norm,Real.dist_eq,mul_comm]
    exact norm_scoredPutStrikeRow_sub_le hs hspot hscore k l
  exact hLip.continuous

end DufetelleMath.MathematicalFinance
