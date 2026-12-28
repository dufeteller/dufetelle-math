/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ComplexCauchyBounds
import Foundations.Analysis.PreconditionedResidual

/-! Price and modified-target residual budgets on a contraction tube. -/

open Filter Metric Set
open scoped NNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

section Jacobian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [NormedSpace ℂ E] in
private theorem norm_le_center_add_radius {x z : E} {r : ℝ}
    (hz : z ∈ closedBall x r) : ‖z‖ ≤ ‖x‖ + r := by
  have h := (dist_triangle z x (0 : E)).trans (add_le_add_left (mem_closedBall.mp hz) _)
  simpa only [dist_zero_right, add_comm r] using h

/-- On an interior tube the complex Jacobian varies by a second
Cauchy estimate integrated along the segment. -/
theorem norm_fderiv_sub_le_of_complexBall_tube {f : E → F} {R M r : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hM : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M)
    (hr : 0 ≤ r) {x y : E} (hx : ‖x‖ + r < R) (hy : ‖y-x‖ ≤ r) :
    ‖fderiv ℂ f y - fderiv ℂ f x‖ ≤ 4*M/(R-‖x‖-r)^2 * ‖y-x‖ := by
  let S := closedBall x r
  have hS (z : E) (hz : z ∈ S) : ‖z‖ ≤ ‖x‖ + r := norm_le_center_add_radius hz
  have hSball (z : E) (hz : z ∈ S) : z ∈ ball (0 : E) R :=
    mem_ball_zero_iff.mpr ((hS z hz).trans_lt hx)
  have hC : ContDiffOn ℂ 2 f (ball 0 R) := hf.contDiffOn isOpen_ball.uniqueDiffOn
  have hCd : ContDiffOn ℂ 1 (fderiv ℂ f) (ball 0 R) :=
    hC.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hJ : ∀ z ∈ S, DifferentiableAt ℂ (fderiv ℂ f) z := fun z hz =>
    ((hCd.differentiableOn (by norm_num)) z (hSball z hz)).differentiableAt
      (isOpen_ball.mem_nhds (hSball z hz))
  have hM₀ := (norm_nonneg (f x)).trans (hM x (hSball x (mem_closedBall_self hr)))
  have hslack : 0 < R-‖x‖-r := by linarith
  have hbound (z : E) (hz : z ∈ S) : ‖fderiv ℂ (fderiv ℂ f) z‖ ≤ 4*M/(R-‖x‖-r)^2 := by
    rw [← norm_iteratedFDeriv_one (fderiv ℂ f), norm_iteratedFDeriv_fderiv]
    have hb := norm_iteratedFDeriv_le_of_complexBall_remaining hf hM (n := 2) (by decide)
      (x := z) ((hS z hz).trans_lt hx)
    have hden : R-‖x‖-r ≤ R-‖z‖ := by linarith [hS z hz]
    have hfrac : 2/(R-‖z‖) ≤ 2/(R-‖x‖-r) :=
      div_le_div_of_nonneg_left (by norm_num) hslack hden
    refine hb.trans ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (by norm_num) (sub_pos.mpr ((hS z hz).trans_lt hx)).le) hfrac 2) hM₀).trans_eq ?_)
    field_simp [hslack.ne']
    ring
  exact (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le hJ hbound
    (mem_closedBall_self hr) (mem_closedBall.mpr (by simpa only [dist_eq_norm] using hy))

/-- The bound used by the preconditioned residual tube. It has the
geometric denominator from two directions and is valid simultaneously
at all points of the smaller ball. -/
theorem norm_preconditioned_jacobian_le_of_complexBall_tube
    {f : E → F} {R M r γ : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball 0 R)) (hM : ∀ z ∈ ball 0 R, ‖f z‖ ≤ M)
    (L : F →L[ℂ] E) (hr : 0 ≤ r) {x y : E} (hx : 2*r < R-‖x‖) (hy : ‖y-x‖ ≤ r)
    (hγ : ‖ContinuousLinearMap.id ℂ E - L.comp (fderiv ℂ f x)‖ ≤ γ) :
    ‖ContinuousLinearMap.id ℂ E - L.comp (fderiv ℂ f y)‖ ≤
      γ + 4*‖L‖*M*r/((R-‖x‖)^2*(1-2*r/(R-‖x‖))) := by
  let s := R-‖x‖
  have hs : 0 < s := by dsimp [s]; linarith
  have hsr : 0 < s-r := by dsimp [s]; linarith
  have hs2r : 0 < s-2*r := sub_pos.mpr hx
  have hx' : ‖x‖+r < R := by linarith
  have hM₀ := (norm_nonneg (f x)).trans (hM x (mem_ball_zero_iff.mpr (by linarith)))
  have hD y' := ContinuousLinearMap.opNorm_comp_le L (fderiv ℂ f y' - fderiv ℂ f x)
  have hA := norm_fderiv_sub_le_of_complexBall_tube hf hM hr hx' hy
  have hfComp : ContinuousLinearMap.id ℂ E - L.comp (fderiv ℂ f y) =
      (ContinuousLinearMap.id ℂ E - L.comp (fderiv ℂ f x)) -
        L.comp (fderiv ℂ f y - fderiv ℂ f x) := by
    rw [ContinuousLinearMap.comp_sub]
    abel
  rw [hfComp]
  calc
    _ ≤ ‖ContinuousLinearMap.id ℂ E - L.comp (fderiv ℂ f x)‖ +
        ‖L.comp (fderiv ℂ f y - fderiv ℂ f x)‖ := norm_sub_le _ _
    _ ≤ γ + ‖L‖*(4*M/(s-r)^2*r) := by
      refine add_le_add hγ ((hD y).trans ?_)
      exact mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left hy (by positivity))) (norm_nonneg _)
    _ = γ + (4*‖L‖*M*r)/(s-r)^2 := by ring
    _ ≤ γ + (4*‖L‖*M*r)/(s*(s-2*r)) := by
      refine add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (mul_pos hs hs2r) ?_)
      nlinarith only [sq_nonneg r]
    _ = _ := by
      change γ + (4*‖L‖*M*r)/(s*(s-2*r)) = γ + 4*‖L‖*M*r/(s^2*(1-2*r/s))
      have hden : s*(s-2*r) = s^2*(1-2*r/s) := by field_simp [hs.ne']
      rw [hden]

end Jacobian

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup V] [NormedSpace ℂ V]

omit [CompleteSpace E] in
/-- A first derivative Cauchy bound controls the price difference on the
whole smaller ball by the remaining complex radius. -/
theorem norm_price_sub_le_of_complexBall_tube {P : E → V} {R M r : ℝ}
    (hP : AnalyticOnNhd ℂ P (ball 0 R)) (hM : ∀ z ∈ ball 0 R, ‖P z‖ ≤ M)
    {x y : E} (hr : 0 ≤ r) (hx : ‖x‖ + r < R) (hy : y ∈ closedBall x r) :
    ‖P y - P x‖ ≤ (M/(R-‖x‖-r))*‖y-x‖ := by
  have hS (z : E) (hz : z ∈ closedBall x r) : ‖z‖ ≤ ‖x‖ + r := norm_le_center_add_radius hz
  have h₂ (z : E) (hz : z ∈ closedBall x r) : z ∈ ball (0 : E) R :=
    mem_ball_zero_iff.mpr ((hS z hz).trans_lt hx)
  apply (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hP z (h₂ z hz)).differentiableAt) _ (mem_closedBall_self hr) hy
  intro z hz
  have hb := norm_iteratedFDeriv_le_of_complexBall_remaining hP hM (n := 1) (by decide)
    (x := z) ((hS z hz).trans_lt hx)
  have hM₀ := (norm_nonneg (P z)).trans (hM z (h₂ z hz))
  rw [norm_iteratedFDeriv_one] at hb
  calc
    _ ≤ M/(R-‖z‖) := by simpa only [Nat.cast_one, pow_one, one_div, div_eq_mul_inv, mul_comm, mul_one] using hb
    _ ≤ _ := div_le_div_of_nonneg_left hM₀ (by linarith) (by linarith [hS z hz])

omit [CompleteSpace E] in
/-- A norm bound for the holomorphic market map gives the Jacobian
majorant used when interpolating the preconditioned defect on an ellipse. -/
theorem norm_preconditioned_jacobian_le_of_complexBall_profile
    {Q : E → F} {R M d : ℝ} {x : E} (B : F →L[ℂ] E)
    (hQ : AnalyticOnNhd ℂ Q (ball 0 R)) (hM : ∀ z ∈ ball 0 R, ‖Q z‖ ≤ M)
    (hx : ‖x‖ ≤ d) (hd : d < R) :
    ‖ContinuousLinearMap.id ℂ E - B.comp (fderiv ℂ Q x)‖ ≤ 1+‖B‖*M/(R-d) := by
  have hinside := hx.trans_lt hd
  have hM₀ := (norm_nonneg (Q x)).trans (hM x (mem_ball_zero_iff.mpr hinside))
  have hb := norm_iteratedFDeriv_le_of_complexBall_remaining hQ hM (n := 1) (by decide) hinside
  have hD : ‖fderiv ℂ Q x‖ ≤ M/(R-d) := by
    rw [norm_iteratedFDeriv_one] at hb
    calc
      _ ≤ M/(R-‖x‖) := by simpa only [Nat.cast_one, pow_one, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hb
      _ ≤ _ := div_le_div_of_nonneg_left hM₀ (sub_pos.mpr hd) (by linarith)
  calc
    _ ≤ ‖ContinuousLinearMap.id ℂ E‖+‖B.comp (fderiv ℂ Q x)‖ := norm_sub_le ..
    _ ≤ 1+‖B‖*(M/(R-d)) := add_le_add ContinuousLinearMap.norm_id_le
      ((ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul_of_nonneg_left hD (norm_nonneg _)))
    _ = _ := by ring

/-- The tube certificate accepts a transverse perturbation of the target
and controls both the distance to the true root and the price error. -/
theorem exists_root_and_price_bound_of_complexBall_tube
    {Q : E → F} {P : E → V} {R M MP r e eP : ℝ}
    (B : F ≃L[ℂ] E) (target transverse : F) (proposal : E) (priceProposal : V)
    (hQ : AnalyticOnNhd ℂ Q (ball 0 R)) (hM : ∀ z ∈ ball 0 R, ‖Q z‖ ≤ M)
    (hP : AnalyticOnNhd ℂ P (ball 0 R)) (hMP : ∀ z ∈ ball 0 R, ‖P z‖ ≤ MP)
    {γ : ℝ≥0} (hγ : γ < 1) (hr : 0 ≤ r) (hr₂ : 2*r < R-‖proposal‖)
    (hJac : ‖ContinuousLinearMap.id ℂ E - B.toContinuousLinearMap.comp (fderiv ℂ Q proposal)‖ +
      4*‖B.toContinuousLinearMap‖*M*r/((R-‖proposal‖)^2*(1-2*r/(R-‖proposal‖))) ≤ γ)
    (hres : ‖B (Q proposal-target)‖ ≤ e) (hprice : ‖P proposal-priceProposal‖ ≤ eP)
    (hsmall : e+‖B transverse‖ ≤ (1-(γ : ℝ))*r) :
    let rStar := (e+‖B transverse‖)/(1-(γ : ℝ))
    ∃ root ∈ closedBall proposal r, Q root = target+transverse ∧
      (∀ y ∈ closedBall proposal r, Q y = target+transverse → y = root) ∧
      ‖root-proposal‖ ≤ rStar ∧
      ‖P root-priceProposal‖ ≤ eP+MP*rStar/(R-‖proposal‖-r) ∧
      ∀ y ∈ closedBall proposal r, ‖y-root‖ ≤ ‖B (Q y-(target+transverse))‖/(1-(γ : ℝ)) := by
  intro rStar
  let G (x : E) := Q x - (target+transverse)
  let Bℝ : F ≃L[ℝ] E :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (f := (B.toContinuousLinearMap.restrictScalars ℝ).toLinearMap)
        (g := (B.symm.toContinuousLinearMap.restrictScalars ℝ).toLinearMap)
        (LinearMap.ext (fun x => B.apply_symm_apply x)) (LinearMap.ext (fun x => B.symm_apply_apply x))
      continuous_toFun := B.continuous
      continuous_invFun := B.symm.continuous }
  have hrad : ‖proposal‖ + r < R := by linarith
  have hin (x : E) (hx : x ∈ closedBall proposal r) : x ∈ ball (0 : E) R :=
    mem_ball_zero_iff.mpr ((norm_le_center_add_radius hx).trans_lt hrad)
  have hγ₀ : (γ : ℝ) < 1 := by exact_mod_cast hγ
  have hres' : ‖Bℝ (G proposal)‖ ≤ e+‖B transverse‖ := by
    change ‖B (Q proposal-(target+transverse))‖ ≤ _
    rw [← sub_sub, map_sub]
    exact (norm_sub_le ..).trans (add_le_add_left hres _)
  obtain ⟨root, hroot, hz, herror⟩ := exists_zero_of_preconditioned_residual G
    (fun z => (fderiv ℂ Q z).restrictScalars ℝ) Bℝ proposal hr hγ
    (fun z hz => (((hQ z (hin z hz)).differentiableAt.hasFDerivAt.sub_const _).restrictScalars ℝ).hasFDerivWithinAt)
    (fun z hz => by
      have hh := norm_preconditioned_jacobian_le_of_complexBall_tube hQ hM
        B.toContinuousLinearMap hr hr₂
          (by simpa only [dist_eq_norm] using mem_closedBall.mp hz) le_rfl
      have heq : ContinuousLinearMap.id ℝ E - Bℝ.toContinuousLinearMap.comp ((fderiv ℂ Q z).restrictScalars ℝ) =
          (ContinuousLinearMap.id ℂ E - B.toContinuousLinearMap.comp (fderiv ℂ Q z)).restrictScalars ℝ := by
        ext v
        rfl
      rw [heq, ContinuousLinearMap.norm_restrictScalars]
      exact hh.trans hJac)
    (hres'.trans hsmall)
  have hs : ‖root-proposal‖ ≤ rStar :=
    ((norm_sub_rev root proposal).le.trans (herror _ (mem_closedBall_self hr))).trans
      (div_le_div_of_nonneg_right hres' (by linarith))
  refine ⟨root, hroot, sub_eq_zero.mp hz, ?_, hs, ?_, herror⟩
  · intro y hy hyq
    have hb := herror y hy
    have hyz : G y = 0 := sub_eq_zero.mpr hyq
    rw [hyz, map_zero, norm_zero, zero_div] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  have hMP₀ := (norm_nonneg (P root)).trans (hMP root (hin root hroot))
  have hDen : 0 < R-‖proposal‖-r := by linarith
  calc
    _ ≤ ‖P root-P proposal‖+‖P proposal-priceProposal‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ (MP/(R-‖proposal‖-r))*‖root-proposal‖+eP :=
      add_le_add (norm_price_sub_le_of_complexBall_tube hP hMP hr hrad hroot) hprice
    _ ≤ (MP/(R-‖proposal‖-r))*rStar+eP := by gcongr
    _ = _ := by ring

omit [CompleteSpace E] in
/-- Strict inclusion in a uniform family of residual balls makes the
pointwise calibrated roots continuous along the market path. -/
theorem continuousOn_roots_of_residual_tube
    {X : Type*} [TopologicalSpace X] (S : Set X) (Q : E → F) (B : F →L[ℂ] E)
    (target : X → F) (center root : X → E) {r R γ : ℝ} (hR : R < r)
    (htarget : ContinuousOn target S) (hcenter : ContinuousOn center S)
    (hsolve : ∀ x ∈ S, Q (root x) = target x)
    (hroot : ∀ x ∈ S, dist (root x) (center x) ≤ R)
    (hres : ∀ x ∈ S, ∀ y ∈ closedBall (center x) r,
      ‖y-root x‖ ≤ ‖B (Q y-target x)‖/(1-γ)) : ContinuousOn root S := by
  intro x hx
  have hb : ∀ᶠ z in 𝓝[S] x, root z ∈ closedBall (center x) r := by
    have hnear := (hcenter x hx).tendsto.eventually
      (ball_mem_nhds (center x) (sub_pos.mpr hR))
    filter_upwards [self_mem_nhdsWithin, hnear] with z hz hdist
    exact mem_closedBall.mpr ((dist_triangle (root z) (center z) (center x)).trans
      (by linarith [hroot z hz]))
  have hc : Tendsto (fun z => ‖B (target z-target x)‖/(1-γ)) (𝓝[S] x) (𝓝 (0 : ℝ)) := by
    have hcont := B.continuous.continuousAt.tendsto.comp ((htarget x hx).tendsto.sub_const (target x))
    simpa only [Function.comp_apply, sub_self, map_zero, norm_zero, zero_div] using hcont.norm.div_const (1-γ)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hc
  filter_upwards [self_mem_nhdsWithin, hb] with z hz hz'
  simpa only [hsolve z hz] using hres x hx (root z) hz'

omit [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] in
/-- Uniqueness in a certified ball preserves a real slice given by the
fixed points of an isometric conjugation. -/
theorem root_fixed_of_equivariant_residual_tube
    (Q : E → F) (σ : E → E) (τ : F → F) (hσ : Isometry σ) {x root : E} {r : ℝ}
    (hx : σ x = x) (target : F) (ht : τ target = target)
    (hQ : ∀ y ∈ closedBall x r, Q (σ y) = τ (Q y))
    (hr : root ∈ closedBall x r) (he : Q root = target)
    (hu : ∀ y ∈ closedBall x r, Q y = target → y = root) : σ root = root := by
  apply hu
  · rw [mem_closedBall, ← hx, hσ.dist_eq]
    exact mem_closedBall.mp hr
  · rw [hQ root hr, he, ht]

end DufetelleMath.Analysis
