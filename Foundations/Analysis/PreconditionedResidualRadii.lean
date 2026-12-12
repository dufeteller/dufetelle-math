import Foundations.Analysis.PreconditionedResidual
import Mathlib.Analysis.Calculus.ImplicitContDiff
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
  obtain ⟨hr, _, hhalf, hsmall, hcenter⟩ := preconditioned_radii_bounds hR hB hH₁ hH₂
  have parts (x : E) (hx : x ∈ closedBall (0 : E) r) : ‖x‖ + ‖e‖ ≤ r + d := by
    exact add_le_add (by simpa only [mem_closedBall, dist_zero_right] using hx) he
  have hdata : ‖e‖ ≤ R / 2 := by linarith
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
          _ ≤ B * H₂ * (r + d) :=
            mul_le_mul_of_nonneg_left (parts x hx) (by positivity)
          _ ≤ 1 / 2 := hsmall
  have move : ‖L (G 0 e)‖ ≤ (1 - ((1 / 2 : ℝ≥0) : ℝ)) * r := by
    calc
      ‖L (G 0 e)‖ ≤ ‖L.toContinuousLinearMap‖ * ‖G 0 e‖ := L.toContinuousLinearMap.le_opNorm _
      _ ≤ B * (H₁ * ‖e‖) := mul_le_mul hL (hres e hdata) (norm_nonneg _) hB.le
      _ ≤ B * H₁ * d := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hH₁.le) hB.le
      _ ≤ (1 - ((1 / 2 : ℝ≥0) : ℝ)) * r := by
        push_cast
        linarith only [hcenter]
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

end AnalyticBranch

end DufetelleMath.Analysis
