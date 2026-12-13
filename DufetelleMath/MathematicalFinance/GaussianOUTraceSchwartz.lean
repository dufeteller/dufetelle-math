import DufetelleMath.MathematicalFinance.GaussianOUTrace
import Foundations.Analysis.SchwartzQuadraticExponential

/-! Schwartz regularity of the joint Gaussian OU trace. -/

open ProbabilityTheory
open scoped SchwartzMap NNReal

namespace DufetelleMath.MathematicalFinance

noncomputable section

private def traceExponent (b : ℝ) (σ₂ : ℝ≥0) (p : ℝ × ℝ) : ℝ :=
  -(p.1)^2/2 - (p.2-b*p.1)^2/(2*(σ₂ : ℝ))

private theorem traceExponent_temperate (b : ℝ) (σ₂ : ℝ≥0) :
    (traceExponent b σ₂).HasTemperateGrowth := by
  have hx : (Prod.fst : ℝ × ℝ → ℝ).HasTemperateGrowth :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth
  have hy : (Prod.snd : ℝ × ℝ → ℝ).HasTemperateGrowth :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasTemperateGrowth
  unfold traceExponent
  simp only [div_eq_mul_inv]
  fun_prop

private theorem traceExponent_quadratic (b : ℝ) {σ₂ : ℝ≥0} (hσ : σ₂ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℝ × ℝ, traceExponent b σ₂ p ≤ -c*‖p‖^2 := by
  let v := (σ₂ : ℝ)
  have hv : 0 < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
  let c := min (1/(2*(1+2*b^2))) (1/(4*v))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcb : c*(1+2*b^2) ≤ 1/2 := by
    calc
      _ ≤ (1/(2*(1+2*b^2)))*(1+2*b^2) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ = _ := by field_simp
  have hcv : c*2 ≤ 1/(2*v) := by
    calc
      _ ≤ (1/(4*v))*2 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
      _ = _ := by ring
  refine ⟨c, hc, fun p => ?_⟩
  have hnorm : ‖p‖^2 ≤ p.1^2+p.2^2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_def]
    split_ifs <;> rw [sq_abs] <;> linarith [sq_nonneg p.1, sq_nonneg p.2]
  have hsum : p.1^2+p.2^2 ≤ (1+2*b^2)*p.1^2 + 2*(p.2-b*p.1)^2 := by
    nlinarith [sq_nonneg (p.2-2*b*p.1)]
  have hele : c*‖p‖^2 ≤ -traceExponent b σ₂ p := by
    calc
      _ ≤ c * ((1+2*b^2)*p.1^2 + 2*(p.2-b*p.1)^2) :=
        mul_le_mul_of_nonneg_left (hnorm.trans hsum) hc.le
      _ = (c*(1+2*b^2))*p.1^2 + (c*2)*(p.2-b*p.1)^2 := by ring
      _ ≤ (1/2)*p.1^2 + (1/(2*v))*(p.2-b*p.1)^2 := add_le_add
        (mul_le_mul_of_nonneg_right hcb (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hcv (sq_nonneg _))
      _ = _ := by unfold traceExponent v; ring
  linarith

private def schwartzTraceComponent (b : ℝ) {σ₂ : ℝ≥0} (hσ : σ₂ ≠ 0) : 𝓢(ℝ × ℝ, ℝ) :=
  let h := traceExponent_quadratic b hσ
  ((√(2*Real.pi))⁻¹ * (√(2*Real.pi*(σ₂ : ℝ)))⁻¹) •
    (Analysis.schwartzExpOfQuadraticUpperBound _ (traceExponent_temperate b σ₂) h.choose_spec.1 h.choose_spec.2)

private theorem schwartzTraceComponent_apply (b : ℝ) {σ₂ : ℝ≥0} (hσ : σ₂ ≠ 0) (p : ℝ × ℝ) :
    schwartzTraceComponent b hσ p = gaussianPDFReal 0 1 p.1 * gaussianPDFReal (b*p.1) σ₂ p.2 := by
  change _ * Real.exp (traceExponent b σ₂ p) = _
  simp only [traceExponent, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [sub_eq_add_neg, ← neg_div, Real.exp_add]
  ring

/-- The positive Gaussian mixture density has all Schwartz seminorms finite. -/
def gaussianOUTraceSchwartzDensity (b : ℝ) {σ₂ : ℝ≥0} (hσ : σ₂ ≠ 0) : 𝓢(ℝ × ℝ, ℝ) :=
  (1/2 : ℝ) • (schwartzTraceComponent b hσ + schwartzTraceComponent (-b) hσ)

@[simp] theorem gaussianOUTraceSchwartzDensity_apply (b : ℝ) {σ₂ : ℝ≥0} (hσ : σ₂ ≠ 0) (p : ℝ × ℝ) :
    gaussianOUTraceSchwartzDensity b hσ p = gaussianOUTraceDensity b σ₂ p := by
  change (1/2 : ℝ) * (schwartzTraceComponent b hσ p + schwartzTraceComponent (-b) hσ p) = _
  simp only [schwartzTraceComponent_apply, gaussianOUTraceDensity, neg_mul]
  ring

end
end DufetelleMath.MathematicalFinance
