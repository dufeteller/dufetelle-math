/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.MeanValue

/-! Quadratic Taylor bounds from the local Lipschitz derivative estimate. -/

open Set
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- A Lipschitz bound on the derivative from a fixed base point gives a
quadratic Taylor bound on every segment from that point inside the ball. -/
theorem norm_taylor_remainder_le_of_derivative_lipschitz
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (D : E → E →L[ℝ] F) (x : E) {R K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ z ∈ Metric.ball x R, HasFDerivAt f (D z) z)
    (hLip : ∀ z ∈ Metric.ball x R, ‖D z-D x‖ ≤ K*‖z-x‖)
    {y : E} (hy : y ∈ Metric.ball x R) :
    ‖f y-f x-D x (y-x)‖ ≤ K*‖y-x‖^2 := by
  let ρ := ‖y-x‖
  let s := Metric.closedBall x ρ
  have hs : s ⊆ Metric.ball x R := by
    intro z hz
    rw [Metric.mem_ball,dist_eq_norm]
    exact (by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz : ‖z-x‖ ≤ ρ).trans_lt
      (by simpa only [dist_eq_norm] using Metric.mem_ball.mp hy)
  have hx : x ∈ s := Metric.mem_closedBall_self (norm_nonneg _)
  have hys : y ∈ s := Metric.mem_closedBall.mpr (dist_eq_norm y x).le
  have hRes := (convex_closedBall x ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (φ := D x) (C := K*ρ) (fun z hz => (hD z (hs hz)).hasFDerivWithinAt)
    (fun z hz => (hLip z (hs hz)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz) hK)) hx hys
  exact hRes.trans_eq (by dsimp only [ρ]; ring)

end DufetelleMath.Analysis
