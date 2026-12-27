/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ContractiveFixedPointDerivative
import Foundations.Analysis.ContinuousCurveDifferentiation

/-! Locally Lipschitz derivatives of contractive implicit branches. -/

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- Uniform quadratic update remainders make a contractive implicit
branch differentiable with a locally Lipschitz derivative. -/
theorem fderiv_fixedPoint_local_lipschitz_of_uniform_remainder
    {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : G × E → E) (u : G → E) (D : G → G × E →L[ℝ] E) (g₀ : G)
    {R κ C M : ℝ} (hR : 0 < R) (hκ : κ < 1) (hM : 0 ≤ M)
    (hFixed : ∀ g ∈ Metric.ball g₀ R, Φ (g,u g) = u g)
    (hLip : ∀ g ∈ Metric.ball g₀ R, ∀ g' ∈ Metric.ball g₀ R, ‖u g'-u g‖ ≤ C*‖g'-g‖)
    (hFeedback : ∀ g ∈ Metric.ball g₀ R, ‖(D g).comp (ContinuousLinearMap.inr ℝ G E)‖ ≤ κ)
    (hRemainder : ∀ g ∈ Metric.ball g₀ R, ∀ g' ∈ Metric.ball g₀ R,
      ‖Φ (g',u g')-Φ (g,u g)-D g (g'-g,u g'-u g)‖ ≤ M*‖(g'-g,u g'-u g)‖^2) :
    let K := (1-κ)⁻¹*M*(max 1 C)^2
    (∀ g ∈ Metric.ball g₀ R, HasFDerivAt u (fderiv ℝ u g) g) ∧
      (∀ g ∈ Metric.ball g₀ R, ∀ g' ∈ Metric.ball g₀ R,
        ‖u g'-u g-(fderiv ℝ u g) (g'-g)‖ ≤ K*‖g'-g‖^2) ∧
      ∀ g ∈ Metric.closedBall g₀ (R/4), ∀ g' ∈ Metric.closedBall g₀ (R/4),
        ‖fderiv ℝ u g'-fderiv ℝ u g‖ ≤ 6*K*‖g'-g‖ := by
  intro K
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hκ.le)) hM) (sq_nonneg _)
  have h (g : G) (hg : g ∈ Metric.ball g₀ R) :
      HasFDerivAt u (fderiv ℝ u g) g ∧ ∀ g' ∈ Metric.ball g₀ R,
        ‖u g'-u g-(fderiv ℝ u g) (g'-g)‖ ≤ K*‖g'-g‖^2 := by
    obtain ⟨A,_,_,_,hWithin,hRemain⟩ := hasFDerivWithinAt_fixedPoint_of_quadratic_remainder
      Φ u (Metric.ball g₀ R) g hg (D g) hκ (hFeedback g hg) hM hFixed (hLip g hg) (hRemainder g hg)
    have hAt := hWithin.hasFDerivAt (Metric.isOpen_ball.mem_nhds hg)
    rw [hAt.fderiv]
    exact ⟨hAt,hRemain⟩
  refine ⟨fun g hg => (h g hg).1,fun g hg => (h g hg).2,fun g hg g' hg' => ?_⟩
  exact norm_linearResponse_sub_le_of_uniform_quadratic_remainder u (fderiv ℝ u) g₀ hR hK
    (fun x hx y hy => (h x hx).2 y hy) hg hg'

end DufetelleMath.Analysis
