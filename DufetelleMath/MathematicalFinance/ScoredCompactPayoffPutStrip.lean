/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.PutStrikeScoreContinuity
import DufetelleMath.MathematicalFinance.SmilePutSelection
import Mathlib.MeasureTheory.Integral.Prod

/-! Passing a scored compact payoff through its exact strip of puts. -/

open Filter Function MeasureTheory

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The scored sensitivity of a compact payoff is the strike integral of
the scored put sensitivities, with the payoff's second derivative as weight. -/
theorem scoredCompactPayoff_eq_putStrip {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hf'' : Continuous (deriv (deriv f))) (hfC : HasCompactSupport f)
    {spot : Ω → ℝ} {score : Ω → E} (hs : Measurable spot)
    (hspot : ∀ᵐ ω ∂μ, 0 ≤ spot ω) (hscore : Integrable score μ) :
    (∫ ω, f (spot ω) • score ω ∂μ) =
      ∫ k, deriv (deriv f) k • scoredPutStrikeRow (μ := μ) spot score k := by
  let w := deriv (deriv f)
  let b (k : ℝ) := |k| * |w k|
  let F (k : ℝ) (ω : Ω) : E := (w k*putPayoff k (spot ω)) • score ω
  have hwC : HasCompactSupport w := hfC.deriv.deriv
  have hb : Integrable b volume :=
    (continuous_abs.mul hf''.abs).integrable_of_hasCompactSupport hwC.abs.mul_left
  have hCoeff : Measurable (fun z : ℝ × Ω => w z.1*putPayoff z.1 (spot z.2)) :=
    (hf''.measurable.comp measurable_fst).mul
      ((measurable_fst.sub (hs.comp measurable_snd)).max measurable_const)
  have hMeas : AEStronglyMeasurable (uncurry F) (volume.prod μ) :=
    hCoeff.aestronglyMeasurable.smul hscore.aestronglyMeasurable.comp_snd
  have hF : Integrable (uncurry F) (volume.prod μ) := by
    apply (hb.mul_prod hscore.norm).mono' hMeas
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hspot] with z hz
    change ‖(w z.1*putPayoff z.1 (spot z.2)) • score z.2‖ ≤ b z.1*‖score z.2‖
    have hp : |putPayoff z.1 (spot z.2)| ≤ |z.1| := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ hz).trans (le_abs_self _)) (abs_nonneg _)
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans_eq (mul_comm _ _)
  calc
    _ = ∫ ω, ∫ k, F k ω ∂volume ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun ω => ?_)
      change _ = ∫ k, (w k*putPayoff k (spot ω)) • score ω
      rw [integral_smul_const,← compactPayoff_eq_integral_putStrip hf hf' hf'' hfC]
    _ = ∫ k, ∫ ω, F k ω ∂μ := (integral_integral_swap hF).symm
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun k => ?_)
      simp only [F,w,mul_smul,integral_smul,scoredPutStrikeRow]

end DufetelleMath.MathematicalFinance
