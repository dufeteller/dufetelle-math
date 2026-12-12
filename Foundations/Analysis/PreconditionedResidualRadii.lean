import Foundations.Analysis.PreconditionedResidual

/-! Explicit radii for a preconditioned equation with perturbed data. -/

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

end DufetelleMath.Analysis
