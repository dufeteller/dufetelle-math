import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Pointwise bounds for products and division by a scalar function. -/

open Filter
open scoped ContDiff Topology

namespace DufetelleMath.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The operator norm version of the scalar product rule for a vector-valued function. -/
theorem norm_fderiv_smul_le {a : E → ℝ} {f : E → F} {z : E}
    (ha : DifferentiableAt ℝ a z) (hf : DifferentiableAt ℝ f z) :
    ‖fderiv ℝ (fun x => a x • f x) z‖ ≤
      ‖a z‖ * ‖fderiv ℝ f z‖ + ‖fderiv ℝ a z‖ * ‖f z‖ := by
  change ‖fderiv ℝ (a • f) z‖ ≤ _
  rw [fderiv_smul ha hf]
  exact (norm_add_le _ _).trans_eq (by rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply])

theorem norm_fderiv_mul_le {f g : E → ℝ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    ‖fderiv ℝ (fun x => f x * g x) z‖ ≤
      ‖f z‖ * ‖fderiv ℝ g z‖ + ‖g z‖ * ‖fderiv ℝ f z‖ := by
  simpa only [smul_eq_mul, mul_comm ‖g z‖] using norm_fderiv_smul_le hf hg

/-- A lower bound on the magnitude of the denominator controls the derivative
of a normed-space-valued function divided by that scalar denominator. -/
theorem norm_fderiv_inv_smul_le
    {f : E → F} {g : E → ℝ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    {c U V W : ℝ} (hc : 0 < c) (hgc : c ≤ ‖g z‖)
    (hU : ‖f z‖ ≤ U) (hV : ‖fderiv ℝ f z‖ ≤ V) (hW : ‖fderiv ℝ g z‖ ≤ W) :
    ‖fderiv ℝ (fun x => (g x)⁻¹ • f x) z‖ ≤ U / c^2 * W + V / c := by
  have hgn : g z ≠ 0 := by
    intro h
    simp [h] at hgc
    exact (not_le_of_gt hc) hgc
  have hinv := (hasDerivAt_inv hgn).comp_hasFDerivAt z hg.hasFDerivAt
  have hd : ‖fderiv ℝ (fun x => (g x)⁻¹) z‖ = ‖-(g z^2)⁻¹‖ * ‖fderiv ℝ g z‖ := by
    change ‖fderiv ℝ ((fun y : ℝ => y⁻¹) ∘ g) z‖ = _
    rw [hinv.fderiv, norm_smul]
  have hb₁ : ‖(g z)⁻¹‖ ≤ c⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ hc hgc
  have hb₂ : ‖-(g z^2)⁻¹‖ ≤ (c^2)⁻¹ := by
    rw [norm_neg, norm_inv, norm_pow]
    exact inv_anti₀ (sq_pos_of_pos hc) (by gcongr)
  have hW0 : 0 ≤ W := (norm_nonneg _).trans hW
  calc
    _ ≤ ‖(g z)⁻¹‖ * ‖fderiv ℝ f z‖ + ‖-(g z^2)⁻¹‖ * ‖fderiv ℝ g z‖ * ‖f z‖ := by
      rw [← hd]
      exact norm_fderiv_smul_le hinv.differentiableAt hf
    _ ≤ c⁻¹ * V + (c^2)⁻¹ * W * U := by gcongr
    _ = _ := by ring

/-- Scalar division inherits the same bound in terms of the magnitude of the denominator. -/
theorem norm_fderiv_div_le {f g : E → ℝ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    {c U V W : ℝ} (hc : 0 < c) (hgc : c ≤ ‖g z‖)
    (hU : ‖f z‖ ≤ U) (hV : ‖fderiv ℝ f z‖ ≤ V) (hW : ‖fderiv ℝ g z‖ ≤ W) :
    ‖fderiv ℝ (fun x => f x / g x) z‖ ≤ U / c^2 * W + V / c := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using norm_fderiv_inv_smul_le hf hg hc hgc hU hV hW

/-- Evaluation of the quotient rule requires differentiability and a nonzero denominator
at the point of evaluation. -/
theorem fderiv_div_apply_eq {f g : E → ℝ} {z : E}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (hgn : g z ≠ 0) (u : E) :
    fderiv ℝ (fun x => f x / g x) z u =
      (fderiv ℝ f z u * g z - f z * fderiv ℝ g z u) / (g z * g z) := by
  have hinv := (hasDerivAt_inv hgn).comp_hasFDerivAt z hg.hasFDerivAt
  have hh := hf.hasFDerivAt.mul hinv
  change fderiv ℝ (f * ((fun y : ℝ => y⁻¹) ∘ g)) z u = _
  rw [hh.fderiv]
  simp only [add_apply, smul_apply,
    smul_eq_mul, Function.comp_apply]
  field_simp
  ring

/-- Local second-order control of a quotient in a fixed direction. The estimate
is linear in the numerator bounds and uses only the denominator magnitude at the point. -/
theorem norm_fderiv_directional_div_le {f g : E → ℝ} {z : E}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (u : E) (c B M : ℝ)
    (hc : 0 < c) (hB : 0 ≤ B) (hM : 0 ≤ M) (hgc : c ≤ ‖g z‖)
    (hf0 : ‖f z‖ ≤ B * M) (hg0 : ‖g z‖ ≤ B)
    (hf1 : ‖fderiv ℝ f z‖ ≤ B * M) (hg1 : ‖fderiv ℝ g z‖ ≤ B)
    (hfu0 : ‖fderiv ℝ f z u‖ ≤ B * M) (hgu0 : ‖fderiv ℝ g z u‖ ≤ B)
    (hfu1 : ‖fderiv ℝ (fun x => fderiv ℝ f x u) z‖ ≤ B * M)
    (hgu1 : ‖fderiv ℝ (fun x => fderiv ℝ g x u) z‖ ≤ B) :
    ‖fderiv ℝ (fun x => fderiv ℝ (fun y => f y / g y) x u) z‖ ≤
      (4 * B^4 / c^4 + 4 * B^2 / c^2) * M := by
  let fu := fun x => fderiv ℝ f x u
  let gu := fun x => fderiv ℝ g x u
  let N := fun x => fu x * g x - f x * gu x
  let D := fun x => g x * g x
  have hgn : g z ≠ 0 := by
    intro h
    simp [h] at hgc
    exact (not_le_of_gt hc) hgc
  have he : (fun x => fderiv ℝ (fun y => f y / g y) x u) =ᶠ[𝓝 z] (fun x => N x / D x) := by
    have hg_ne := (hg.continuousAt.ne_iff_eventually_ne continuousAt_const).mp hgn
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num), hg_ne] with x hfx hgx hnx
    exact fderiv_div_apply_eq (hfx.differentiableAt (by norm_num))
      (hgx.differentiableAt (by norm_num)) hnx u
  rw [he.fderiv_eq]
  have hfd := hf.differentiableAt (by norm_num)
  have hgd := hg.differentiableAt (by norm_num)
  have hfud : DifferentiableAt ℝ fu z :=
    ((hf.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hgud : DifferentiableAt ℝ gu z :=
    ((hg.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hNd : DifferentiableAt ℝ N z :=
    (hfud.mul hgd).sub (hfd.mul hgud)
  have hDd : DifferentiableAt ℝ D z := hgd.mul hgd
  have hN0 : ‖N z‖ ≤ 2 * B^2 * M := by
    calc
      _ ≤ ‖fu z * g z‖ + ‖f z * gu z‖ := norm_sub_le _ _
      _ = ‖fu z‖ * ‖g z‖ + ‖f z‖ * ‖gu z‖ := by rw [norm_mul, norm_mul]
      _ ≤ (B * M) * B + (B * M) * B := by gcongr
      _ = _ := by ring
  have hN1 : ‖fderiv ℝ N z‖ ≤ 4 * B^2 * M := by
    change ‖fderiv ℝ (fu * g - f * gu) z‖ ≤ _
    rw [fderiv_sub (hfud.mul hgd) (hfd.mul hgud)]
    calc
      _ ≤ ‖fderiv ℝ (fun x => fu x * g x) z‖ + ‖fderiv ℝ (fun x => f x * gu x) z‖ := norm_sub_le _ _
      _ ≤ (‖fu z‖ * ‖fderiv ℝ g z‖ + ‖g z‖ * ‖fderiv ℝ fu z‖) +
          (‖f z‖ * ‖fderiv ℝ gu z‖ + ‖gu z‖ * ‖fderiv ℝ f z‖) :=
        add_le_add (norm_fderiv_mul_le hfud hgd)
          (norm_fderiv_mul_le hfd hgud)
      _ ≤ ((B * M) * B + B * (B * M)) + ((B * M) * B + B * (B * M)) := by gcongr
      _ = _ := by ring
  have hD1 : ‖fderiv ℝ D z‖ ≤ 2 * B^2 := by
    calc
      _ ≤ ‖g z‖ * ‖fderiv ℝ g z‖ + ‖g z‖ * ‖fderiv ℝ g z‖ :=
        norm_fderiv_mul_le hgd hgd
      _ ≤ B * B + B * B := by gcongr
      _ = _ := by ring
  have hD0 : c^2 ≤ ‖D z‖ := by
    rw [show D z = g z * g z from rfl, norm_mul, ← pow_two]
    gcongr
  exact (norm_fderiv_div_le hNd hDd (sq_pos_of_pos hc) hD0 hN0 hN1 hD1).trans_eq
    (by ring)

end DufetelleMath.Analysis
