import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-! The continuous market derivative of the leading short-reset coefficient. -/

open MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

variable {D : Type*} [TopologicalSpace D] [CompactSpace D]
  [MeasurableSpace D] [OpensMeasurableSpace D] {μ : Measure D} {weight : D → ℝ}

private theorem integrable_weighted_continuousCurve (hW : Integrable weight μ) (u : C(D, ℝ)) :
    Integrable (fun x => weight x*u x) μ := by
  apply (hW.norm.const_mul ‖u‖).mono' (hW.aestronglyMeasurable.mul u.continuous.measurable.aestronglyMeasurable)
  filter_upwards with x
  change ‖weight x*u x‖ ≤ ‖u‖*‖weight x‖
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm x) (norm_nonneg _)

/-- Integration against the fibre weight is a continuous linear
functional on continuous market curves with their sup norm. -/
noncomputable def shortResetWeightedIntegral (hW : Integrable weight μ) : C(D, ℝ) →L[ℝ] ℝ := by
  let L : C(D, ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun u => ∫ x, weight x*u x ∂μ
    map_add' := fun u v => by
      simp only [ContinuousMap.add_apply,mul_add,
        integral_add (integrable_weighted_continuousCurve hW u) (integrable_weighted_continuousCurve hW v)]
    map_smul' := fun r u => by
      simp only [ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
      simp_rw [show ∀ x, weight x*(r*u x) = r*(weight x*u x) by intro x; ring]
      rw [integral_const_mul]
  }
  refine L.mkContinuous (∫ x, ‖weight x‖ ∂μ) fun u => ?_
  have hMono (x : D) : ‖weight x*u x‖ ≤ ‖weight x‖*‖u‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (u.norm_coe_le_norm x) (norm_nonneg _)
  calc
    ‖L u‖ ≤ ∫ x, ‖weight x*u x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖weight x‖*‖u‖ ∂μ := integral_mono_ae (integrable_weighted_continuousCurve hW u).norm
      (hW.norm.mul_const _) (ae_of_all μ hMono)
    _ = _ := by rw [integral_mul_const,mul_comm]

theorem shortResetWeightedIntegral_apply (hW : Integrable weight μ) (u : C(D, ℝ)) :
    shortResetWeightedIntegral hW u = ∫ x, weight x*u x ∂μ := rfl

/-- The normalized leading short-reset coefficient from (49.1). -/
noncomputable def shortResetQuadratic (hW : Integrable weight μ) (u : C(D, ℝ)) : ℝ :=
  3*shortResetWeightedIntegral hW (u^2)

/-- The Fréchet derivative of the leading coefficient is represented by
the market density `6 * weight * u`. -/
theorem hasFDerivAt_shortResetQuadratic (hW : Integrable weight μ) (u : C(D, ℝ)) :
    ∃ L : C(D, ℝ) →L[ℝ] ℝ, HasFDerivAt (shortResetQuadratic hW) L u ∧
      ∀ v : C(D, ℝ), L v = 6*(∫ x, weight x*u x*v x ∂μ) := by
  have h := ((shortResetWeightedIntegral hW).hasFDerivAt.comp u
    (hasFDerivAt_pow (𝕜 := ℝ) 2 (x := u))).const_mul (3:ℝ)
  refine ⟨_,h,fun v => ?_⟩
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
    nsmul_eq_mul,smul_eq_mul,shortResetWeightedIntegral_apply,ContinuousMap.mul_apply]
  simp only [show 2-1 = (1:ℕ) by decide,pow_one]
  change 3*(∫ x, weight x*(2*u x*v x) ∂μ) = 6*(∫ x, weight x*u x*v x ∂μ)
  have hInt : (∫ x, weight x*(2*u x*v x) ∂μ) = 2*(∫ x, weight x*u x*v x ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all μ (fun x => by ring)
  rw [hInt]
  ring

/-- The quadratic remainder is exact, before the separate
small-horizon approximation of the physical reset. -/
theorem shortResetQuadratic_exact_remainder (hW : Integrable weight μ) (u v : C(D, ℝ)) :
    shortResetQuadratic hW (u+v)-shortResetQuadratic hW u-
      6*(∫ x, weight x*u x*v x ∂μ) = 3*(∫ x, weight x*(v x)^2 ∂μ) := by
  let L := shortResetWeightedIntegral hW
  have hPow : (u+v)^2 = u^2+2 • (u*v)+v^2 := by ring
  change 3*L ((u+v)^2)-3*L (u^2)-6*(∫ x, weight x*u x*v x ∂μ) = _
  rw [hPow,map_add,map_add,map_nsmul]
  simp only [L,shortResetWeightedIntegral_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,nsmul_eq_mul]
  simp_rw [mul_assoc (weight _) (u _) (v _)]
  ring

/-- The exact quadratic remainder is bounded by the integral of the
absolute weight times the square of the uniform market increment. -/
theorem abs_shortResetQuadratic_remainder_le (hW : Integrable weight μ) (u v : C(D, ℝ)) :
    |shortResetQuadratic hW (u+v)-shortResetQuadratic hW u-
      6*(∫ x, weight x*u x*v x ∂μ)| ≤ 3*(∫ x, |weight x| ∂μ)*‖v‖^2 := by
  rw [shortResetQuadratic_exact_remainder hW,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num)]
  have hPoint (x : D) : |weight x*(v x)^2| ≤ |weight x| * ‖v‖^2 := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using v.norm_coe_le_norm x) 2)
      (abs_nonneg _)
  have hInt := (integrable_weighted_continuousCurve hW (v^2)).abs
  simp only [ContinuousMap.pow_apply] at hInt
  have hBound : |∫ x, weight x*(v x)^2 ∂μ| ≤ ∫ x, |weight x| * ‖v‖^2 ∂μ :=
    abs_integral_le_integral_abs.trans
      (integral_mono_ae hInt (hW.abs.mul_const _) (ae_of_all μ hPoint))
  exact (mul_le_mul_of_nonneg_left hBound (by norm_num)).trans_eq
    (by rw [integral_mul_const,mul_assoc])

/-- The exact fibre quotient gives the same leading coefficient either
in the observed variance or in the square of the physical leverage. -/
theorem shortReset_marketCoefficient_eq_leverage (a q₀ q₁ q₂ : ℝ) :
    3*a^2*(q₀^2*q₂/q₁^2) = 3*(a*q₀/q₁)^2*q₂ := by
  rw [div_pow,mul_pow]
  ring

end DufetelleMath.MathematicalFinance
