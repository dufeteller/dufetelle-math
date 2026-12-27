/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PreconditionedResidual
import Foundations.Analysis.TaylorSegmentRemainder
import Foundations.Analysis.ComplexPriceCauchy

/-! Corrected payoff and adjoint differentiation for a nonlinear residual. -/

open Filter Metric Set Topology
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.Analysis

/-- One step of block forward substitution. Iterating this equivalence
handles the scalar and marked lines, including a line driven by the trace
of earlier lines. -/
noncomputable def lowerBlockEquiv
    {𝕜 E F G H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (A : E ≃L[𝕜] F) (C : G ≃L[𝕜] H) (K : E →L[𝕜] H) : (E × G) ≃L[𝕜] (F × H) where
  toFun z := (A z.1, K z.1 + C z.2)
  invFun b := (A.symm b.1, C.symm (b.2 - K (A.symm b.1)))
  left_inv z := by simp
  right_inv b := by simp
  map_add' z z' := by
    ext
    all_goals simp only [Prod.fst_add, Prod.snd_add, map_add]
    all_goals abel
  map_smul' r z := by simp [smul_add]
  continuous_toFun := (A.continuous.comp continuous_fst).prodMk
    ((K.continuous.comp continuous_fst).add (C.continuous.comp continuous_snd))
  continuous_invFun := (A.symm.continuous.comp continuous_fst).prodMk
    (C.symm.continuous.comp (continuous_snd.sub (K.continuous.comp
      (A.symm.continuous.comp continuous_fst))))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The state residual and the adjoint defect control the corrected payoff
with the quadratic Taylor term and its exact factor of one half. -/
theorem exists_corrected_payoff_error [CompleteSpace E] [CompleteSpace F]
    {G : E → F} {U : Set E} (hU : IsOpen U) (hG : ContDiffOn ℝ 2 G U)
    (L : F ≃L[ℝ] E) (payoff : E →L[ℝ] ℝ) (adjoint : F →L[ℝ] ℝ)
    {center reconstructed : E} {radius H : ℝ} (hradius : 0 ≤ radius)
    {q : ℝ≥0} (hq : q < 1)
    (hball : closedBall center radius ⊆ U)
    (hreconstructed : reconstructed ∈ closedBall center radius)
    (hself : MapsTo (fun z => z - L (G z)) (closedBall center radius) (closedBall center radius))
    (hJac : ∀ z ∈ closedBall center radius,
      ‖ContinuousLinearMap.id ℝ E - L.toContinuousLinearMap.comp (fderiv ℝ G z)‖ ≤ q)
    (hH : ∀ z ∈ closedBall center radius, ‖iteratedFDeriv ℝ 2 G z‖ ≤ H) :
    ∃ z ∈ closedBall center radius, G z = 0 ∧
      (∀ y ∈ closedBall center radius, G y = 0 → y = z) ∧
      let error := ‖L (G reconstructed)‖ / (1 - (q : ℝ))
      ‖z - reconstructed‖ ≤ error ∧
      |payoff z - (payoff reconstructed - adjoint (G reconstructed))| ≤
        ‖payoff - adjoint.comp (fderiv ℝ G reconstructed)‖ * error +
          ‖adjoint‖ * H * error ^ 2 / 2 := by
  have hDeriv (z : E) (hz : z ∈ closedBall center radius) :
      HasFDerivAt G (fderiv ℝ G z) z :=
    ((hG.contDiffAt (hU.mem_nhds (hball hz))).differentiableAt (by decide)).hasFDerivAt
  obtain ⟨z, hz, hzero, hunique, herror⟩ :=
    exists_unique_zero_of_preconditioned_ball G (fderiv ℝ G) L center hradius hq
      (fun y hy => (hDeriv y hy).hasFDerivWithinAt) hJac hself
  refine ⟨z, hz, hzero, hunique, ?_⟩
  let error := ‖L (G reconstructed)‖ / (1 - (q : ℝ))
  let v := z - reconstructed
  have hv : ‖v‖ ≤ error := by
    simpa only [v, error, norm_sub_rev] using herror reconstructed hreconstructed
  refine ⟨hv, ?_⟩
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      reconstructed + t • v ∈ closedBall center radius :=
    (convex_closedBall center radius).add_smul_sub_mem hreconstructed hz ht
  let remainder := G z - G reconstructed - fderiv ℝ G reconstructed v
  have hTaylor : ‖remainder‖ ≤ H * ‖v‖ ^ 2 / 2 := by
    have h := norm_first_order_taylor_segment_remainder_le hU hG reconstructed v
      (fun t ht => hball (hseg t ht)) (fun t ht => hH _ (hseg t ht))
    have hendpoint : reconstructed + v = z := by dsimp [v]; abel
    rwa [hendpoint] at h
  let defect := payoff - adjoint.comp (fderiv ℝ G reconstructed)
  have hidentity : payoff z - (payoff reconstructed - adjoint (G reconstructed)) =
      defect v - adjoint remainder := by
    simp only [defect, remainder, sub_apply, ContinuousLinearMap.comp_apply,
      hzero, map_sub, map_zero]
    rw [show payoff v = payoff z - payoff reconstructed by simp [v]]
    ring
  have hHnonneg := (norm_nonneg _).trans (hH reconstructed hreconstructed)
  change |payoff z - (payoff reconstructed - adjoint (G reconstructed))| ≤
    ‖defect‖ * error + ‖adjoint‖ * H * error ^ 2 / 2
  rw [hidentity, ← Real.norm_eq_abs]
  calc
    ‖defect v - adjoint remainder‖ ≤ ‖defect v‖ + ‖adjoint remainder‖ := norm_sub_le _ _
    _ ≤ ‖defect‖ * ‖v‖ + ‖adjoint‖ * ‖remainder‖ :=
      add_le_add (defect.le_opNorm v) (adjoint.le_opNorm remainder)
    _ ≤ ‖defect‖ * error + ‖adjoint‖ * (H * error ^ 2 / 2) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hv (norm_nonneg _)) ?_
      refine mul_le_mul_of_nonneg_left (hTaylor.trans ?_) (norm_nonneg _)
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by gcongr) hHnonneg) (by norm_num)
    _ = _ := by ring

/-- Differentiating the full residual identity gives the reference adjoint price
derivative. The inverse of the state Jacobian is applied to the data residual. -/
theorem hasFDerivAt_payoff_of_residual_branch
    {𝕜 E F M : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup M] [NormedSpace 𝕜 M]
    {G : E × M → F} {branch : M → E} {d : M} {branch' : M →L[𝕜] E}
    (L : E ≃L[𝕜] F) (D : M →L[𝕜] F) (payoff : E →L[𝕜] 𝕜)
    (hbranch : HasFDerivAt branch branch' d)
    (hG : HasFDerivAt G (L.toContinuousLinearMap.comp (ContinuousLinearMap.fst 𝕜 E M) +
      D.comp (ContinuousLinearMap.snd 𝕜 E M)) (branch d, d))
    (hzero : ∀ᶠ m in 𝓝 d, G (branch m, m) = 0) :
    HasFDerivAt (fun m => payoff (branch m))
      (-((payoff.comp L.symm.toContinuousLinearMap).comp D)) d := by
  let curve (m : M) := (branch m, m)
  have hcurve : HasFDerivAt curve (branch'.prod (ContinuousLinearMap.id 𝕜 M)) d :=
    hbranch.prodMk (hasFDerivAt_id (𝕜 := 𝕜) d)
  have hcompose := hG.comp (f := curve) d hcurve
  have hconst : HasFDerivAt (fun m => G (branch m, m)) 0 d :=
    (hasFDerivAt_const (𝕜 := 𝕜) (0 : F) d).congr_of_eventuallyEq hzero
  have hEq := hcompose.unique hconst
  have hpayoff := payoff.hasFDerivAt.comp d hbranch
  have hderivative : payoff.comp branch' = -((payoff.comp L.symm.toContinuousLinearMap).comp D) := by
    ext h
    have hh := congrArg (fun f : M →L[𝕜] F => f h) hEq
    change L (branch' h) + D h = 0 at hh
    have hsolve : L.symm (D h) = -(branch' h) := by
      have hm : D h = -L (branch' h) := eq_neg_of_add_eq_zero_right hh
      rw [hm, map_neg, L.symm_apply_apply]
    change payoff (branch' h) = -(payoff (L.symm (D h)))
    rw [hsolve, map_neg, neg_neg]
  simpa only [Function.comp_def, hderivative] using hpayoff

/-- A complex price budget on the market sphere bounds the error of the
adjoint tangent price throughout the half-ball. -/
theorem norm_adjoint_tangent_payoff_error
    {X Y Market : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [NormedAddCommGroup Market] [NormedSpace ℂ Market]
    {G : X × Market → Y} {branch : Market → X} {d : Market}
    {branch' : Market →L[ℂ] X} (L : X ≃L[ℂ] Y) (D : Market →L[ℂ] Y)
    (payoff : X →L[ℂ] ℂ) (hbranch : HasFDerivAt branch branch' d)
    (hG : HasFDerivAt G (L.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℂ X Market) +
      D.comp (ContinuousLinearMap.snd ℂ X Market)) (branch d, d))
    (hzero : ∀ᶠ m in 𝓝 d, G (branch m, m) = 0)
    {r : ℝ≥0} (hr : 0 < r) {P : ℝ} (hP₀ : 0 ≤ P)
    (hprice : DiffContOnCl ℂ (fun m => payoff (branch m)) (ball d r))
    (hP : ∀ m ∈ sphere d r, ‖payoff (branch m)‖ ≤ P) {h : Market} (hh : ‖h‖ ≤ (r : ℝ) / 2) :
    ‖payoff (branch (d + h)) - (payoff (branch d) - payoff (L.symm (D h)))‖ ≤
      2 * P * ‖h‖ ^ 2 / (r : ℝ) ^ 2 := by
  have adjoint := hasFDerivAt_payoff_of_residual_branch L D payoff hbranch hG hzero
  have bound := norm_frechet_cauchy_linear_remainder_le_halfBall
    (fun m => payoff (branch m)) d hr hP₀ hprice hP hh
  rw [adjoint.fderiv] at bound
  simp only [neg_apply, ContinuousLinearMap.comp_apply] at bound
  convert bound using 2
  abel

end DufetelleMath.Analysis
