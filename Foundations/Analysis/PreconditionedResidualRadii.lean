/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PreconditionedResidual
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Ring.Units

/-! Explicit radii and local analytic branches for a preconditioned equation with perturbed data. -/

open Metric
open scoped NNReal

namespace DufetelleMath.Analysis

/-- The state and data radii control the total displacement, the variation
of the preconditioned derivative, and the residual at the reference state. -/
theorem preconditioned_radii_bounds {R B H₁ H₂ : ℝ} (hR : 0 < R)
    (hB : 0 < B) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) :
    let r := min (R / 4) ((4 * B * H₂)⁻¹)
    let d := min r (r / (2 * B * H₁))
    0 < r ∧ 0 < d ∧ r + d ≤ R / 2 ∧
      B * H₂ * (r + d) ≤ 1 / 2 ∧ B * H₁ * d ≤ r / 2 := by
  intro r d
  have B₁ : 0 < 2 * B * H₁ := by positivity
  have B₂ : 0 < 4 * B * H₂ := by positivity
  have rpos : 0 < r := lt_min (by positivity) (inv_pos.mpr B₂)
  have dpos : 0 < d := lt_min rpos (div_pos rpos B₁)
  have dr : d ≤ r := min_le_left _ _
  have rR : r ≤ R / 4 := min_le_left _ _
  have hr₂ : r * (4 * B * H₂) ≤ 1 :=
    (le_div_iff₀ B₂).mp (by simpa only [one_div] using
      (min_le_right (R / 4) ((4 * B * H₂)⁻¹)))
  have hd₁ : d * (2 * B * H₁) ≤ r :=
    (le_div_iff₀ B₁).mp (min_le_right _ _)
  have hdr := mul_le_mul_of_nonneg_left dr (show 0 ≤ B * H₂ by positivity)
  exact ⟨rpos, dpos, by linarith, by linarith only [hr₂, hdr], by linarith only [hd₁]⟩

/-- At the state radius, a half-radius bound on the displacement at the origin
suffices for the contraction. It can include an additive source perturbation. -/
theorem exists_zero_of_preconditioned_radius_of_displacement
    {E F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D]
    (G : E → D → F) (G' : E → D → E →L[ℝ] F) (L : F ≃L[ℝ] E)
    {R B H₂ : ℝ} (hR : 0 < R) (hB : 0 < B) (hH₂ : 0 < H₂)
    (hL : ‖L.toContinuousLinearMap‖ ≤ B)
    (hJ : L.toContinuousLinearMap.comp (G' 0 0) = ContinuousLinearMap.id ℝ E)
    (hD : ∀ x e, ‖x‖ + ‖e‖ ≤ R / 2 → HasFDerivAt (fun y => G y e) (G' x e) x)
    (hcurv : ∀ x e, ‖x‖ + ‖e‖ ≤ R / 2 →
      ‖G' x e - G' 0 0‖ ≤ H₂ * (‖x‖ + ‖e‖)) :
    let r := min (R / 4) ((4 * B * H₂)⁻¹)
    ∀ e : D, ‖e‖ ≤ r → ‖L (G 0 e)‖ ≤ r / 2 → ∃ x ∈ closedBall (0 : E) r, G x e = 0 ∧
      (∀ y ∈ closedBall (0 : E) r, G y e = 0 → y = x) ∧
      ∀ y ∈ closedBall (0 : E) r, ‖y - x‖ ≤ 2 * ‖L (G y e)‖ := by
  intro r e he hm
  have hr : 0 < r := lt_min (by positivity) (inv_pos.mpr (by positivity))
  have hhalf : r+r ≤ R/2 := by
    have hb : r ≤ R/4 := min_le_left _ _
    linarith
  have hsmall : B * H₂ * (r+r) ≤ 1/2 := by
    have hb : r ≤ (4*B*H₂)⁻¹ := min_le_right _ _
    have hp : 0 < 4*B*H₂ := by positivity
    have hi := mul_le_mul_of_nonneg_right hb hp.le
    rw [inv_mul_cancel₀ hp.ne'] at hi
    nlinarith only [hi]
  have parts (x : E) (hx : x ∈ closedBall (0 : E) r) : ‖x‖ + ‖e‖ ≤ r + r := by
    exact add_le_add (by simpa only [mem_closedBall, dist_zero_right] using hx) he
  have reduce (x : E) (hx : x ∈ closedBall (0 : E) r) :
      ‖ContinuousLinearMap.id ℝ E - L.toContinuousLinearMap.comp (G' x e)‖ ≤ (1 / 2 : ℝ) := by
    rw [← hJ, ← ContinuousLinearMap.comp_sub]
    calc
      ‖L.toContinuousLinearMap.comp (G' 0 0 - G' x e)‖ ≤
          ‖L.toContinuousLinearMap‖ * ‖G' 0 0 - G' x e‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B * (H₂ * (‖x‖ + ‖e‖)) :=
        mul_le_mul hL (by rw [norm_sub_rev]; exact hcurv x e ((parts x hx).trans hhalf)) (norm_nonneg _) hB.le
      _ ≤ 1 / 2 := by
        calc
          B * (H₂ * (‖x‖ + ‖e‖)) = B * H₂ * (‖x‖ + ‖e‖) := by ring
          _ ≤ B * H₂ * (r + r) :=
            mul_le_mul_of_nonneg_left (parts x hx) (by positivity)
          _ ≤ 1 / 2 := hsmall
  have move : ‖L (G 0 e)‖ ≤ (1 - ((1 / 2 : ℝ≥0) : ℝ)) * r := by
    convert hm using 1
    push_cast
    ring
  obtain ⟨x,hx,hx0,herr⟩ := exists_zero_of_preconditioned_residual
    (fun x => G x e) (fun x => G' x e) L 0 hr.le (q := (1 / 2 : ℝ≥0)) (by norm_num)
    (fun x hx => (hD x e ((parts x hx).trans hhalf)).hasFDerivWithinAt)
    (fun x hx => by exact_mod_cast reduce x hx) move
  have error (y : E) (hy : y ∈ closedBall (0 : E) r) :
      ‖y - x‖ ≤ 2 * ‖L (G y e)‖ := by
    refine (herr y hy).trans_eq ?_
    push_cast
    ring
  refine ⟨x,hx,hx0,fun y hy hzero => sub_eq_zero.mp (norm_eq_zero.mp ?_),error⟩
  exact le_antisymm (by simpa only [hzero, map_zero, norm_zero, mul_zero] using error y hy) (norm_nonneg _)

/-- The explicit radii produce a unique nearby zero for each allowed datum.
The conclusion includes the a posteriori bound for every trial state in the
same ball. The hypotheses bound the original derivative and residual. -/
theorem exists_zero_of_preconditioned_radii
    {E F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D]
    (G : E → D → F) (G' : E → D → E →L[ℝ] F) (L : F ≃L[ℝ] E)
    {R B H₁ H₂ : ℝ} (hR : 0 < R) (hB : 0 < B) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hL : ‖L.toContinuousLinearMap‖ ≤ B)
    (hJ : L.toContinuousLinearMap.comp (G' 0 0) = ContinuousLinearMap.id ℝ E)
    (hD : ∀ x e, ‖x‖ + ‖e‖ ≤ R / 2 → HasFDerivAt (fun y => G y e) (G' x e) x)
    (hcurv : ∀ x e, ‖x‖ + ‖e‖ ≤ R / 2 →
      ‖G' x e - G' 0 0‖ ≤ H₂ * (‖x‖ + ‖e‖))
    (hres : ∀ e, ‖e‖ ≤ R / 2 → ‖G 0 e‖ ≤ H₁ * ‖e‖) :
    let r := min (R / 4) ((4 * B * H₂)⁻¹)
    let d := min r (r / (2 * B * H₁))
    ∀ e : D, ‖e‖ ≤ d → ∃ x ∈ closedBall (0 : E) r, G x e = 0 ∧
      (∀ y ∈ closedBall (0 : E) r, G y e = 0 → y = x) ∧
      ∀ y ∈ closedBall (0 : E) r, ‖y - x‖ ≤ 2 * ‖L (G y e)‖ := by
  intro r d e he
  obtain ⟨hr, hd, hhalf, _, hcenter⟩ := preconditioned_radii_bounds hR hB hH₁ hH₂
  have hdata : ‖e‖ ≤ R / 2 := by linarith
  have move : ‖L (G 0 e)‖ ≤ r/2 := by
    calc
      ‖L (G 0 e)‖ ≤ ‖L.toContinuousLinearMap‖ * ‖G 0 e‖ := L.toContinuousLinearMap.le_opNorm _
      _ ≤ B * (H₁ * ‖e‖) := mul_le_mul hL (hres e hdata) (norm_nonneg _) hB.le
      _ ≤ B * H₁ * d := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hH₁.le) hB.le
      _ ≤ r/2 := hcenter
  exact exists_zero_of_preconditioned_radius_of_displacement G G' L hR hB hH₂ hL hJ hD hcurv
    e (he.trans (min_le_left _ _)) move

/-- The state radius still works with a fixed additive source. A quarter
of the state radius can be allotted to each of the data and the source. -/
theorem exists_zero_of_preconditioned_forced_radii
    {E F D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup D]
    (G : E → D → F) (G' : E → D → E →L[ℝ] F) (L : F ≃L[ℝ] E)
    {R B H₁ H₂ : ℝ} (hR : 0 < R) (hB : 0 < B) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂)
    (hL : ‖L.toContinuousLinearMap‖ ≤ B)
    (hJ : L.toContinuousLinearMap.comp (G' 0 0) = ContinuousLinearMap.id ℝ E)
    (hD : ∀ x e, ‖x‖ + ‖e‖ ≤ R / 2 → HasFDerivAt (fun y => G y e) (G' x e) x)
    (hcurv : ∀ x e, ‖x‖ + ‖e‖ ≤ R / 2 →
      ‖G' x e - G' 0 0‖ ≤ H₂ * (‖x‖ + ‖e‖))
    (hres : ∀ e, ‖e‖ ≤ R / 2 → ‖G 0 e‖ ≤ H₁ * ‖e‖) :
    let r := min (R / 4) ((4 * B * H₂)⁻¹)
    let d := min r (r / (4 * B * H₁))
    ∀ (e : D) (f : F), ‖e‖ ≤ d → B * ‖f‖ ≤ r/4 →
      ∃ x ∈ closedBall (0 : E) r, G x e = f ∧
        (∀ y ∈ closedBall (0 : E) r, G y e = f → y = x) ∧
        ∀ y ∈ closedBall (0 : E) r, ‖y - x‖ ≤ 2 * ‖L (G y e - f)‖ := by
  intro r d e f he hf
  have her : ‖e‖ ≤ r := he.trans (min_le_left _ _)
  have her' : ‖e‖ ≤ R / 4 := her.trans (min_le_left _ _)
  have hdata : ‖e‖ ≤ R / 2 := by linarith
  have hmove : B * (H₁ * ‖e‖) ≤ r/4 := by
    have h := (le_div_iff₀ (show 0 < 4*B*H₁ by positivity)).mp (he.trans (min_le_right _ _))
    nlinarith only [h]
  have move : ‖L (G 0 e - f)‖ ≤ r/2 := by
    calc
      _ ≤ ‖L.toContinuousLinearMap‖ * ‖G 0 e - f‖ := L.toContinuousLinearMap.le_opNorm _
      _ ≤ B * (H₁ * ‖e‖ + ‖f‖) := mul_le_mul hL
        ((norm_sub_le _ _).trans (add_le_add (hres e hdata) le_rfl)) (norm_nonneg _) hB.le
      _ ≤ r/2 := by rw [mul_add]; linarith only [hmove,hf]
  obtain ⟨x,hx,hx₀,hu,herr⟩ := exists_zero_of_preconditioned_radius_of_displacement
    (fun x e => G x e - f) G' L hR hB hH₂ hL hJ (fun x e h => (hD x e h).sub_const f)
    hcurv e her move
  exact ⟨x,hx,sub_eq_zero.mp hx₀,fun y hy hy₀ => hu y hy (sub_eq_zero.mpr hy₀),herr⟩

open Filter
open scoped ContDiff Topology

section AnalyticBranch

variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [NormedSpace ℝ E] [CompleteSpace E] [CompleteSpace X] [CompleteSpace Y] in
/-- The preconditioned residual bound gives continuity of the zero branch at each
datum where the residual is continuous in the data. -/
theorem continuousAt_branch_of_residual_bound
    {F : E × X → Y} {u : E → X} {e : E}
    (L : Y →L[ℝ] X) (hF : ContinuousAt (fun d => F (d, u e)) e)
    (hzero : F (e, u e) = 0)
    (herr : ∀ᶠ d in 𝓝 e, ‖u e - u d‖ ≤ 2 * ‖L (F (d, u e))‖) : ContinuousAt u e := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : ContinuousAt (fun d => 2 * ‖L (F (d, u e))‖) e :=
    continuousAt_const.mul (L.continuous.continuousAt.comp hF).norm
  have hlim : Tendsto (fun d => 2 * ‖L (F (d, u e))‖) (𝓝 e) (𝓝 0) := by
    simpa only [ContinuousAt, hzero, map_zero, norm_zero, mul_zero] using hc
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  exact herr.mono fun d hd => (norm_sub_rev (u d) (u e)).trans_le hd

/-- A continuous branch of solutions to an analytic residual is analytic at
every point where the state derivative of that residual is invertible. -/
theorem analyticAt_branch_of_eventually_residual_eq
    {F : E × X → Y} {u : E → X} {e : E}
    (hu : ContinuousAt u e)
    (hF : AnalyticAt ℝ F (e, u e))
    (hsol : ∀ᶠ d in 𝓝 e, F (d, u d) = F (e, u e))
    (hinv : (fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X).IsInvertible) :
    AnalyticAt ℝ u e ∧
      fderiv ℝ u e = -(fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X).inverse ∘L
        (fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inl ℝ E X) := by
  have hc : ContDiffAt ℝ ω F (e, u e) := hF.contDiffAt
  have hω : (ω : ℕ∞ω) ≠ 0 := by simp
  let ψ := hc.implicitFunction hω hinv
  have hs : AnalyticAt ℝ ψ e := (hc.contDiffAt_implicitFunction hω hinv).analyticAt
  have hcont : Tendsto (fun d => (d, u d)) (𝓝 e) (𝓝 (e, u e)) :=
    continuousAt_id.prodMk hu
  have he := hcont.eventually (hc.eventually_apply_eq_iff_implicitFunction hω hinv)
  have heq : ψ =ᶠ[𝓝 e] u := by filter_upwards [he, hsol] with d hd hd' using hd.mp hd'
  exact ⟨hs.congr heq, heq.fderiv_eq.symm.trans (hc.hasStrictFDerivAt_implicitFunction hω hinv).hasFDerivAt.fderiv⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [CompleteSpace Y] in
/-- A preconditioned state derivative within one half of the identity is
invertible, with inverse norm at most twice the preconditioner bound. -/
theorem isInvertible_and_norm_inverse_le_of_preconditioned_half
    (A : X →L[ℝ] Y) (L : Y ≃L[ℝ] X) {B : ℝ} (hB : ‖L.toContinuousLinearMap‖ ≤ B)
    (hA : ‖ContinuousLinearMap.id ℝ X - L.toContinuousLinearMap.comp A‖ ≤ 1 / 2) :
    A.IsInvertible ∧ ‖A.inverse‖ ≤ 2*B := by
  let J := L.toContinuousLinearMap.comp A
  let δ : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - J
  have hn : ‖δ‖ < 1 := hA.trans_lt (by norm_num)
  have hunit : IsUnit J := by
    have he : (1 : X →L[ℝ] X) - δ = J := sub_sub_cancel _ _
    exact he ▸ (Units.oneSub δ hn).isUnit
  have hJ : J.IsInvertible := by
    have hj := ContinuousLinearMap.isUnit_iff_bijective.mp hunit
    exact ⟨ContinuousLinearEquiv.ofBijective J
      (LinearMap.ker_eq_bot.mpr hj.injective) (LinearMap.range_eq_top.mpr hj.surjective), rfl⟩
  have he : L.symm.toContinuousLinearMap.comp J = A := by
    ext1 x
    exact L.symm_apply_apply (A x)
  have hi : A.IsInvertible := he ▸ ContinuousLinearMap.isInvertible_equiv.comp hJ
  refine ⟨hi, A.inverse.opNorm_le_bound (by linarith only [hB, norm_nonneg L.toContinuousLinearMap]) ?_⟩
  intro y
  let x := A.inverse y
  have hy : A x = y := hi.self_apply_inverse y
  have hd : ‖δ x‖ ≤ (1/2 : ℝ) * ‖x‖ :=
    (δ.le_opNorm x).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg x))
  have hl : ‖L y‖ ≤ B * ‖y‖ :=
    (L.toContinuousLinearMap.le_opNorm y).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg y))
  have hx : δ x + L y = x := by
    change x - L (A x) + L y = x
    rw [hy, sub_add_cancel]
  have hb : ‖x‖ ≤ ‖δ x‖ + ‖L y‖ := (congrArg (fun z : X => ‖z‖) hx).symm.le.trans (norm_add_le (δ x) (L y))
  linarith only [hd, hl, hb]

/-- The first derivative estimate of Section 5 for a continuous analytic residual branch. -/
theorem norm_fderiv_branch_le
    {F : E × X → Y} {u : E → X} {e : E}
    (hu : ContinuousAt u e)
    (hF : AnalyticAt ℝ F (e, u e))
    (hsol : ∀ᶠ d in 𝓝 e, F (d, u d) = F (e, u e))
    (hinv : (fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X).IsInvertible)
    {B H₁ : ℝ} (hB : ‖(fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X).inverse‖ ≤ 2*B)
    (h₁ : ‖fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inl ℝ E X‖ ≤ H₁) :
    ‖fderiv ℝ u e‖ ≤ 2*B*H₁ := by
  let A : Y →L[ℝ] X := (fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X).inverse
  let L : E →L[ℝ] Y := fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inl ℝ E X
  have he : fderiv ℝ u e = (-A).comp L :=
    (analyticAt_branch_of_eventually_residual_eq hu hF hsol hinv).2
  rw [he]
  calc
    ‖(-A).comp L‖ ≤ ‖-A‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le (-A) L
    _ = ‖A‖ * ‖L‖ := by rw [norm_neg]
    _ ≤ 2*B*H₁ := mul_le_mul hB h₁ (norm_nonneg L) ((norm_nonneg A).trans hB)

/-- A preconditioned zero branch with the residual bound of equation (4)
is analytic locally and satisfies the first derivative bound of equation (5). -/
theorem analyticAt_and_norm_fderiv_preconditioned_branch
    {F : E × X → Y} {u : E → X} {e : E}
    (L : Y ≃L[ℝ] X) (hF : AnalyticAt ℝ F (e, u e))
    (hsol : ∀ᶠ d in 𝓝 e, F (d, u d) = 0)
    (herr : ∀ᶠ d in 𝓝 e, ‖u e - u d‖ ≤ 2 * ‖L (F (d, u e))‖)
    {B H₁ : ℝ} (hB : ‖L.toContinuousLinearMap‖ ≤ B)
    (hstate : ‖ContinuousLinearMap.id ℝ X -
      L.toContinuousLinearMap.comp (fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X)‖ ≤ 1/2)
    (h₁ : ‖fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inl ℝ E X‖ ≤ H₁) :
    AnalyticAt ℝ u e ∧ ‖fderiv ℝ u e‖ ≤ 2*B*H₁ := by
  have hzero : F (e, u e) = 0 := hsol.self_of_nhds
  have hd : ContinuousAt (fun d => F (d, u e)) e :=
    ContinuousAt.comp₂ (g := fun d : E => d) (h := fun _ : E => u e)
      (x := e) hF.continuousAt continuousAt_id continuousAt_const
  have hc := continuousAt_branch_of_residual_bound L.toContinuousLinearMap hd hzero herr
  have he : ∀ᶠ d in 𝓝 e, F (d, u d) = F (e, u e) :=
    hsol.mono fun _ hz => hz.trans hzero.symm
  obtain ⟨hi, hb⟩ := isInvertible_and_norm_inverse_le_of_preconditioned_half
    (fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X) L hB hstate
  exact ⟨(analyticAt_branch_of_eventually_residual_eq hc hF he hi).1,
    norm_fderiv_branch_le hc hF he hi hb h₁⟩

omit [CompleteSpace E] in
/-- The state contribution to the second derivative of a zero residual is the
negative of the second residual derivative in the first-order directions. -/
theorem branch_second_derivative_equation
    {F : E × X → Y} {u : E → X} {e : E}
    (hu : AnalyticAt ℝ u e) (hF : AnalyticAt ℝ F (e, u e))
    (hsol : ∀ᶠ z in 𝓝 e, F (z, u z) = F (e, u e)) (v w : E) :
    let A := fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X
    A (fderiv ℝ (fderiv ℝ u) e v w) =
      -fderiv ℝ (fderiv ℝ F) (e, u e)
        (v, fderiv ℝ u e v) (w, fderiv ℝ u e w) := by
  intro A
  let ψ (z : E) : E × X := (z, u z)
  let J (z : E) : E →L[ℝ] E × X := (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u z)
  let dF := fderiv ℝ F
  let du := fderiv ℝ u
  have hdF : ∀ᶠ z in 𝓝 e, AnalyticAt ℝ F (ψ z) :=
    ((continuousAt_id.prodMk hu.continuousAt).tendsto).eventually hF.eventually_analyticAt
  have hψ (z : E) (hz : AnalyticAt ℝ u z) : HasFDerivAt ψ (J z) z :=
    (hasFDerivAt_id z).prodMk hz.differentiableAt.hasFDerivAt
  have he : ∀ᶠ z in 𝓝 e, dF (ψ z) (J z w) = (0 : Y) := by
    have hc : (F ∘ ψ) =ᶠ[𝓝 e] (fun _ => F (e, u e)) := hsol
    have heq : ∀ᶠ z in 𝓝 e, (F ∘ ψ) =ᶠ[𝓝 z] (fun _ => F (e, u e)) :=
      hc.eventuallyEq_nhds
    filter_upwards [heq, hu.eventually_analyticAt, hdF] with z hz hzU hzF
    have hd := (hzF.differentiableAt.hasFDerivAt.comp z (hψ z hzU)).fderiv
    have hc' : fderiv ℝ (F ∘ ψ) z = 0 := hz.fderiv_eq.trans (by simp)
    exact congrArg (fun L : E →L[ℝ] Y => L w) (hd.symm.trans hc')
  have hF2 : ContDiffAt ℝ 2 F (ψ e) := hF.contDiffAt
  have hu2 : ContDiffAt ℝ 2 u e := hu.contDiffAt
  have hDF : DifferentiableAt ℝ dF (ψ e) :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hDU : DifferentiableAt ℝ du e :=
    (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  let z₀ : E →L[ℝ] E := 0
  let L : E →L[ℝ] X := (fderiv ℝ du e).flip w
  have hJw : HasFDerivAt (fun z => J z w) (z₀.prod L) e := by
    have hw : HasFDerivAt (fun z => du z w) L e := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        hDU.hasFDerivAt.clm_apply (hasFDerivAt_const w e)
    exact (hasFDerivAt_const w e).prodMk hw
  have hDer := ((hDF.hasFDerivAt.comp e (hψ e hu)).clm_apply hJw).fderiv
  have heq : (fun z => dF (ψ z) (J z w)) =ᶠ[𝓝 e] (fun _ => (0 : Y)) := he
  have hzero : fderiv ℝ (fun z => dF (ψ z) (J z w)) e = 0 := heq.fderiv_eq.trans (by simp)
  have hk := congrArg (fun L : E →L[ℝ] Y => L v) (hDer.symm.trans hzero)
  change A (fderiv ℝ du e v w) +
    fderiv ℝ dF (e, u e) (v, du e v) (w, du e w) = 0 at hk
  exact eq_neg_iff_add_eq_zero.mpr hk

omit [CompleteSpace E] in
/-- The second branch derivative has bound `2 B H₂ (1 + U₁)^2` when the residual
Hessian is bounded on pairs of directions in the sum norm. -/
theorem norm_iteratedFDeriv_two_preconditioned_branch_le
    {F : E × X → Y} {u : E → X} {e : E}
    (hu : AnalyticAt ℝ u e) (hF : AnalyticAt ℝ F (e, u e))
    (hsol : ∀ᶠ z in 𝓝 e, F (z, u z) = F (e, u e))
    (L : Y ≃L[ℝ] X) {B H₂ U₁ : ℝ} (hB : ‖L.toContinuousLinearMap‖ ≤ B)
    (hstate : ‖ContinuousLinearMap.id ℝ X -
      L.toContinuousLinearMap.comp (fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X)‖ ≤ 1/2)
    (hU₁ : ‖fderiv ℝ u e‖ ≤ U₁) (hH₂ : 0 ≤ H₂)
    (h₂ : ∀ z w : E × X,
      ‖fderiv ℝ (fderiv ℝ F) (e, u e) z w‖ ≤ H₂ * (‖z.1‖ + ‖z.2‖) * (‖w.1‖ + ‖w.2‖)) :
    ‖iteratedFDeriv ℝ 2 u e‖ ≤ 2*B*H₂*(1+U₁)^2 := by
  let A := fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X
  obtain ⟨hi, hI⟩ := isInvertible_and_norm_inverse_le_of_preconditioned_half A L hB hstate
  have B0 : 0 ≤ B := (norm_nonneg L.toContinuousLinearMap).trans hB
  have U0 : 0 ≤ U₁ := (norm_nonneg (fderiv ℝ u e)).trans hU₁
  let W (v : E) : E × X := (v, fderiv ℝ u e v)
  have hw (v : E) : ‖(W v).1‖ + ‖(W v).2‖ ≤ (1+U₁)*‖v‖ := by
    change ‖v‖ + ‖fderiv ℝ u e v‖ ≤ _
    have hv := ((fderiv ℝ u e).le_opNorm v).trans (mul_le_mul_of_nonneg_right hU₁ (norm_nonneg v))
    rw [add_mul, one_mul]
    exact add_le_add_right hv _
  let M := fderiv ℝ (fderiv ℝ u) e
  have hM : ‖M‖ ≤ 2*B*H₂*(1+U₁)^2 := by
    apply M.opNorm_le_bound (by positivity)
    intro v
    apply (M v).opNorm_le_bound (by positivity)
    intro w
    let r := fderiv ℝ (fderiv ℝ F) (e, u e) (W v) (W w)
    have hEq : A (M v w) = -r := branch_second_derivative_equation hu hF hsol v w
    have huEq : A.inverse (-r) = M v w :=
      (congrArg (fun y : Y => A.inverse y) hEq).symm.trans (hi.inverse_apply_self (M v w))
    have hr : ‖r‖ ≤ H₂ * ((1+U₁)*‖v‖) * ((1+U₁)*‖w‖) :=
      (h₂ (W v) (W w)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (hw v) hH₂) (hw w)
          (by positivity) (by positivity))
    calc
      ‖M v w‖ = ‖A.inverse (-r)‖ := congrArg (fun x : X => ‖x‖) huEq.symm
      _ ≤ ‖A.inverse‖ * ‖-r‖ := A.inverse.le_opNorm (-r)
      _ = ‖A.inverse‖ * ‖r‖ := by rw [norm_neg]
      _ ≤ (2*B) * (H₂ * ((1+U₁)*‖v‖) * ((1+U₁)*‖w‖)) :=
        mul_le_mul hI hr (norm_nonneg _) (by positivity)
      _ = 2*B*H₂*(1+U₁)^2*‖v‖*‖w‖ := by ring
  have he := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := u) (x := e) (n := 1)
  rw [norm_iteratedFDeriv_one] at he
  exact he.symm.trans_le hM

omit [CompleteSpace E] in
private theorem hasFDerivAt_clm_apply_const
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : E → W →L[ℝ] V} {g' : E →L[ℝ] W →L[ℝ] V} {e : E}
    (h : HasFDerivAt g g' e) (w : W) :
    HasFDerivAt (fun x => g x w) (g'.flip w) e := by
  simpa only [ContinuousLinearMap.comp_zero, zero_add] using h.clm_apply (hasFDerivAt_const w e)

omit [CompleteSpace E] in
/-- The third derivative equation has one cubic residual term and three
Hessian terms, one for each placement of the second branch derivative. -/
theorem branch_third_derivative_equation
    {F : E × X → Y} {u : E → X} {e : E}
    (hu : AnalyticAt ℝ u e) (hF : AnalyticAt ℝ F (e, u e))
    (hsol : ∀ᶠ z in 𝓝 e, F (z, u z) = F (e, u e)) (z v w : E) :
    let A := fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X
    let W (x : E) := (x, fderiv ℝ u e x)
    let V (x y : E) : E × X := (0, fderiv ℝ (fderiv ℝ u) e x y)
    let D₂ := fderiv ℝ (fderiv ℝ F)
    A (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) e z v w) =
      -(fderiv ℝ D₂ (e, u e) (W z) (W v) (W w) + D₂ (e, u e) (V z v) (W w) +
        D₂ (e, u e) (W v) (V z w) + D₂ (e, u e) (W z) (V v w)) := by
  intro A W₀ V₀ D₂
  let ψ (x : E) : E × X := (x, u x)
  let W (x : E) : E →L[ℝ] E × X := (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ u x)
  let V (x : E) (v w : E) : E × X := (0, fderiv ℝ (fderiv ℝ u) x v w)
  let dF := fderiv ℝ F
  let du := fderiv ℝ u
  let d₂u := fderiv ℝ du
  have hdF : ∀ᶠ x in 𝓝 e, AnalyticAt ℝ F (ψ x) :=
    (continuousAt_id.prodMk hu.continuousAt).tendsto.eventually hF.eventually_analyticAt
  have he : (fun x => dF (ψ x) (V x v w) + D₂ (ψ x) (W x v) (W x w)) =ᶠ[𝓝 e]
      (fun _ => (0 : Y)) := by
    have hc : (F ∘ ψ) =ᶠ[𝓝 e] (fun _ => F (e, u e)) := hsol
    have heq : ∀ᶠ x in 𝓝 e, (F ∘ ψ) =ᶠ[𝓝 x] (fun _ => F (e, u e)) := hc.eventuallyEq_nhds
    filter_upwards [heq, hu.eventually_analyticAt, hdF] with x hxe hxu hxF
    have hsolx : ∀ᶠ y in 𝓝 x, F (y,u y) = F (x,u x) :=
      hxe.mono fun y hy => hy.trans hxe.self_of_nhds.symm
    have hx := branch_second_derivative_equation hxu hxF hsolx v w
    change dF (ψ x) (V x v w) = -D₂ (ψ x) (W x v) (W x w) at hx
    exact eq_neg_iff_add_eq_zero.mp hx
  have hψ : HasFDerivAt ψ (W e) e :=
    (hasFDerivAt_id e).prodMk hu.differentiableAt.hasFDerivAt
  let Z₀ : E →L[ℝ] E := 0
  have hW (y : E) : HasFDerivAt (fun x => W x y) (Z₀.prod ((d₂u e).flip y)) e :=
    (hasFDerivAt_const y e).prodMk
      (hasFDerivAt_clm_apply_const hu.fderiv.differentiableAt.hasFDerivAt y)
  have hV : HasFDerivAt (fun x => V x v w)
      (Z₀.prod (((fderiv ℝ d₂u e).flip v).flip w)) e :=
    (hasFDerivAt_const (0 : E) e).prodMk
      (hasFDerivAt_clm_apply_const
        (hasFDerivAt_clm_apply_const hu.fderiv.fderiv.differentiableAt.hasFDerivAt v) w)
  have hfirst := (hF.fderiv.differentiableAt.hasFDerivAt.comp e hψ).clm_apply hV
  have hsecond := ((hF.fderiv.fderiv.differentiableAt.hasFDerivAt.comp e hψ).clm_apply (hW v)).clm_apply (hW w)
  have hder := (hfirst.add hsecond).fderiv
  have hzero : fderiv ℝ (fun x => dF (ψ x) (V x v w) + D₂ (ψ x) (W x v) (W x w)) e = 0 :=
    he.fderiv_eq.trans (by simp)
  have hk := congrArg (fun L : E →L[ℝ] Y => L z) (hder.symm.trans hzero)
  change A (fderiv ℝ d₂u e z v w) + D₂ (ψ e) (W e z) (V e v w) +
    (D₂ (ψ e) (W e v) (V e z w) +
      (D₂ (ψ e) (V e z v) (W e w) + fderiv ℝ D₂ (ψ e) (W e z) (W e v) (W e w))) = 0 at hk
  apply eq_neg_iff_add_eq_zero.mpr
  change A (fderiv ℝ d₂u e z v w) +
    (fderiv ℝ D₂ (ψ e) (W e z) (W e v) (W e w) + D₂ (ψ e) (V e z v) (W e w) +
      D₂ (ψ e) (W e v) (V e z w) + D₂ (ψ e) (W e z) (V e v w)) = 0
  simpa only [add_assoc, add_comm, add_left_comm] using hk

omit [CompleteSpace E] in
/-- The third derivative bound of the preconditioned analytic branch, with
directional bounds on the second and third derivatives of the residual. -/
theorem norm_iteratedFDeriv_three_preconditioned_branch_le
    {F : E × X → Y} {u : E → X} {e : E}
    (hu : AnalyticAt ℝ u e) (hF : AnalyticAt ℝ F (e, u e))
    (hsol : ∀ᶠ z in 𝓝 e, F (z, u z) = F (e, u e))
    (L : Y ≃L[ℝ] X) {B H₂ H₃ U₁ U₂ : ℝ} (hB : ‖L.toContinuousLinearMap‖ ≤ B)
    (hstate : ‖ContinuousLinearMap.id ℝ X -
      L.toContinuousLinearMap.comp (fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X)‖ ≤ 1/2)
    (hU₁ : ‖fderiv ℝ u e‖ ≤ U₁) (hU₂ : ‖iteratedFDeriv ℝ 2 u e‖ ≤ U₂)
    (hH₂ : 0 ≤ H₂) (hH₃ : 0 ≤ H₃)
    (h₂ : ∀ z w : E × X,
      ‖fderiv ℝ (fderiv ℝ F) (e, u e) z w‖ ≤ H₂ * (‖z.1‖ + ‖z.2‖) * (‖w.1‖ + ‖w.2‖))
    (h₃ : ∀ z v w : E × X,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (e, u e) z v w‖ ≤
        H₃ * (‖z.1‖ + ‖z.2‖) * (‖v.1‖ + ‖v.2‖) * (‖w.1‖ + ‖w.2‖)) :
    ‖iteratedFDeriv ℝ 3 u e‖ ≤ 2*B*(H₃*(1+U₁)^3 + 3*H₂*(1+U₁)*U₂) := by
  let A := fderiv ℝ F (e, u e) ∘L ContinuousLinearMap.inr ℝ E X
  obtain ⟨hi, hI⟩ := isInvertible_and_norm_inverse_le_of_preconditioned_half A L hB hstate
  have B0 : 0 ≤ B := (norm_nonneg L.toContinuousLinearMap).trans hB
  have U₁0 : 0 ≤ U₁ := (norm_nonneg (fderiv ℝ u e)).trans hU₁
  have U₂0 : 0 ≤ U₂ := (norm_nonneg (iteratedFDeriv ℝ 2 u e)).trans hU₂
  let R := 1+U₁
  have R0 : 0 ≤ R := by dsimp only [R]; positivity
  let du₁ := fderiv ℝ u e
  let du₂ := fderiv ℝ (fderiv ℝ u) e
  let du₃ := fderiv ℝ (fderiv ℝ (fderiv ℝ u)) e
  let D₂ := fderiv ℝ (fderiv ℝ F) (e,u e)
  let D₃ := fderiv ℝ (fderiv ℝ (fderiv ℝ F)) (e,u e)
  let W (v : E) : E × X := (v, du₁ v)
  let V (v w : E) : E × X := (0, du₂ v w)
  let S (x : E × X) := ‖x.1‖ + ‖x.2‖
  let C := H₃*R^3 + 3*H₂*R*U₂
  have C0 : 0 ≤ C := by dsimp only [C]; positivity
  have hW (v : E) : S (W v) ≤ R*‖v‖ := by
    change ‖v‖ + ‖du₁ v‖ ≤ (1+U₁)*‖v‖
    have hv := (du₁.le_opNorm v).trans (mul_le_mul_of_nonneg_right hU₁ (norm_nonneg v))
    rw [add_mul, one_mul]
    exact add_le_add_right hv _
  have hn₂ : ‖du₂‖ = ‖iteratedFDeriv ℝ 2 u e‖ := by
    simpa only [norm_iteratedFDeriv_one] using
      norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := u) (x := e) (n := 1)
  have hV (v w : E) : S (V v w) ≤ U₂*‖v‖*‖w‖ := by
    change ‖(0 : E)‖ + ‖du₂ v w‖ ≤ _
    rw [norm_zero, zero_add]
    refine ((du₂ v).le_opNorm w).trans ?_
    have h := (du₂.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hn₂.trans_le hU₂) (norm_nonneg v))
    exact mul_le_mul_of_nonneg_right h (norm_nonneg w)
  have hnonneg (x : E × X) : 0 ≤ S x := by dsimp only [S]; positivity
  have bound₂ {x y : E × X} {b₁ b₂ : ℝ} (hx : S x ≤ b₁) (hy : S y ≤ b₂) :
      ‖D₂ x y‖ ≤ H₂*b₁*b₂ :=
    (h₂ x y).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hx hH₂) hy (hnonneg y)
        (mul_nonneg hH₂ ((hnonneg x).trans hx)))
  have bound₃ (z v w : E) : ‖D₃ (W z) (W v) (W w)‖ ≤ H₃*R^3*‖z‖*‖v‖*‖w‖ := by
    refine (h₃ (W z) (W v) (W w)).trans ?_
    calc
      H₃*S (W z)*S (W v)*S (W w) ≤ H₃*(R*‖z‖)*(R*‖v‖)*(R*‖w‖) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left (hW z) hH₃) (hW v) (hnonneg _) (by positivity))
          (hW w) (hnonneg _) (by positivity)
      _ = _ := by ring
  let M := iteratedFDeriv ℝ 3 u e
  apply M.opNorm_le_bound (by positivity)
  intro m
  let z := m 0
  let v := m 1
  let w := m 2
  have he : M m = du₃ z v w := by
    change iteratedFDeriv ℝ 3 u e m = _
    rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]
    rfl
  rw [he, Fin.prod_univ_three]
  let d₃ := D₃ (W z) (W v) (W w)
  let d₁ := D₂ (V z v) (W w)
  let d₂ := D₂ (W v) (V z w)
  let d₀ := D₂ (W z) (V v w)
  let r := d₃+d₁+d₂+d₀
  have hEq : A (du₃ z v w) = -r := branch_third_derivative_equation hu hF hsol z v w
  have huv : A.inverse (-r) = du₃ z v w :=
    (congrArg (fun y : Y => A.inverse y) hEq).symm.trans (hi.inverse_apply_self (du₃ z v w))
  let P := ‖z‖*‖v‖*‖w‖
  have P0 : 0 ≤ P := by dsimp only [P]; positivity
  have h₀ : ‖d₀‖ ≤ H₂*R*U₂*P :=
    (bound₂ (hW z) (hV v w)).trans_eq (by dsimp only [P]; ring)
  have h₁ : ‖d₁‖ ≤ H₂*R*U₂*P :=
    (bound₂ (hV z v) (hW w)).trans_eq (by dsimp only [P]; ring)
  have h₂' : ‖d₂‖ ≤ H₂*R*U₂*P :=
    (bound₂ (hW v) (hV z w)).trans_eq (by dsimp only [P]; ring)
  have h₃' : ‖d₃‖ ≤ H₃*R^3*P := (bound₃ z v w).trans_eq (by dsimp only [P]; ring)
  have hr : ‖r‖ ≤ C*P := by
    calc
      ‖r‖ ≤ ‖d₃‖+‖d₁‖+‖d₂‖+‖d₀‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _ |>.trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ H₃*R^3*P + H₂*R*U₂*P + H₂*R*U₂*P + H₂*R*U₂*P :=
        add_le_add (add_le_add (add_le_add h₃' h₁) h₂') h₀
      _ = C*P := by dsimp only [C]; ring
  calc
    ‖du₃ z v w‖ = ‖A.inverse (-r)‖ := congrArg (fun x : X => ‖x‖) huv.symm
    _ ≤ ‖A.inverse‖*‖-r‖ := A.inverse.le_opNorm _
    _ = ‖A.inverse‖*‖r‖ := by rw [norm_neg]
    _ ≤ (2*B)*(C*P) := mul_le_mul hI hr (norm_nonneg _) (by positivity)
    _ = (2*B*C)*(‖m 0‖*‖m 1‖*‖m 2‖) := by dsimp only [P,z,v,w]; ring

end AnalyticBranch

end DufetelleMath.Analysis
