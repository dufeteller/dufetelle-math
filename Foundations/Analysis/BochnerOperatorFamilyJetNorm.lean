/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedBochnerOperatorFamily
import Foundations.Analysis.BilinearJetNorm

/-! Essential-norm budgets for jets of Bochner loads. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α X Y : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The operator acting on a Bochner load has norm at most the essential
supremum norm of the operator field. -/
theorem norm_lpTopOperatorFamily_apply_le (a : Lp (X →L[ℝ] Y) ⊤ μ) :
    ‖lpTopOperatorFamily μ p a‖ ≤ ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a)
  intro u
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [lpTopOperatorFamily_ae a u,ae_norm_le_boundedBochnerClass a] with t hu ha
  rw [hu]
  exact ((a t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

/-- The (k)-th jet of a varying operator field acting on a varying load
has the binomial bound in the essential and integrable norms. -/
theorem norm_iteratedDeriv_lpTopOperatorFamily_le_of_jet_budgets
    {a : ℝ → Lp (X →L[ℝ] Y) ⊤ μ} {f : ℝ → Lp X p μ} {d : ℝ} {n : ℕ}
    (ha : ContDiff ℝ n a) (hf : ContDiff ℝ n f) {K L : ℝ}
    (hK : ∀ i ≤ n, ‖iteratedDeriv i a d‖ ≤ K) (hL : ∀ i ≤ n, ‖iteratedDeriv i f d‖ ≤ L) :
    ‖iteratedDeriv n (fun t => lpTopOperatorFamily μ p (a t) (f t)) d‖ ≤ (2 : ℝ)^n*K*L := by
  let M := lpTopOperatorFamily (X := X) (Y := Y) μ p
  have hM : ‖M‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a₀
    simpa only [one_mul] using norm_lpTopOperatorFamily_apply_le (p := p) a₀
  simpa only [one_mul] using norm_iteratedDeriv_bilinear_le_of_jet_budgets M ha hf hM hK hL

end DufetelleMath.Analysis
