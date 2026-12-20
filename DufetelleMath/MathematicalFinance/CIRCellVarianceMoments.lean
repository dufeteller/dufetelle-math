import Foundations.Probability.InverseMomentAveraging
import DufetelleMath.MathematicalFinance.HestonBidiskMomentEnvelope

/-! Transfer the CIR first and inverse moments to an integrated-variance cell. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The expected integrated variance is the cell length times the common
factor mean, and the reciprocal moment is bounded by the inverse first
moment divided by that same length. -/
theorem cirCellVariance_direct_and_inverse_moments
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b θ N : ℝ} (hab : a < b) (Y : ℝ → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y))
    (hPos : ∀ᵐ r ∂volume.restrict (Ioc a b), ∀ᵐ w ∂μ, 0 < Y r w)
    (hMean : ∀ᵐ r ∂volume.restrict (Ioc a b), Integrable (Y r) μ ∧ (∫ w, Y r w ∂μ) = θ)
    (hInverse : ∀ᵐ r ∂volume.restrict (Ioc a b),
      Integrable (fun w => (Y r w)⁻¹) μ ∧ (∫ w, (Y r w)⁻¹ ∂μ) ≤ N) :
    let A (w : Ω) := ∫ r in a..b, Y r w
    Measurable A ∧ (∀ᵐ w ∂μ, 0 < A w) ∧
      (∫⁻ w, ENNReal.ofReal (A w) ∂μ) = ENNReal.ofReal (θ*(b-a)) ∧
      (∫⁻ w, ENNReal.ofReal (A w)⁻¹ ∂μ) ≤ ENNReal.ofReal (N/(b-a)) := by
  intro A
  let ν := (volume : Measure ℝ).restrict (Ioc a b)
  let A' (w : Ω) := ∫ r, Y r w ∂ν
  have heA : A = A' := funext fun _ => intervalIntegral.integral_of_le hab.le
  have hν : ν.real univ = b-a := by
    rw [measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have hYP : Integrable (Function.uncurry Y) (ν.prod μ) := by
    refine (integrable_prod_iff hY.aestronglyMeasurable).mpr ⟨hMean.mono fun _ hr => hr.1,?_⟩
    refine (integrable_const θ).congr ?_
    filter_upwards [hPos,hMean] with r hr hmr
    exact hmr.2.symm.trans (integral_congr_ae (hr.mono fun _ hw => (Real.norm_of_nonneg hw.le).symm))
  have hP : ∀ᵐ z ∂ν.prod μ, 0 < Y z.1 z.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const hY)).mpr hPos
  have hPath := (Measure.ae_ae_comm (p := fun (r : ℝ) (w : Ω) => 0 < Y r w)
    (measurableSet_lt measurable_const hY)).1 hPos
  have hPosA' : ∀ᵐ w ∂μ, 0 < A' w := by
    filter_upwards [hPath,hYP.prod_left_ae] with w hw hi
    apply (integral_pos_iff_support_of_nonneg_ae (hw.mono fun _ h => h.le) hi).mpr
    have he : Function.support (fun r => Y r w) =ᵐ[ν] (univ : Set ℝ) :=
      hw.mono fun _ hr => by simp [hr.ne']
    rw [measure_congr he, show ν univ = ENNReal.ofReal (b-a) by simp [ν,Real.volume_Ioc]]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hAi : Integrable A' μ := hYP.integral_prod_right
  have hM : (∫ w, A' w ∂μ) = θ*(b-a) := by
    rw [show (∫ w, A' w ∂μ) = ∫ r, (∫ w, Y r w ∂μ) ∂ν from (integral_integral_swap hYP).symm,
      integral_congr_ae (hMean.mono fun _ h => h.2),integral_const,smul_eq_mul,hν,mul_comm]
  have hInv := DufetelleMath.Probability.integral_inverse_rpow_interval_average_le μ hab Y hY hYP hP
    (by norm_num : (0 : ℝ) < 1) (by simpa only [Real.rpow_neg_one] using hInverse)
  simp only [Real.rpow_neg_one,intervalIntegral.integral_of_le hab.le] at hInv
  have hInvRep (w : Ω) : (A' w)⁻¹ = (b-a)⁻¹*(A' w/(b-a))⁻¹ := by
    rw [div_eq_mul_inv,mul_inv,inv_inv]
    field_simp [sub_ne_zero.mpr hab.ne']
  have hInvA : Integrable (fun w => (A' w)⁻¹) μ ∧ (∫ w, (A' w)⁻¹ ∂μ) ≤ N/(b-a) := by
    simp_rw [hInvRep]
    refine ⟨hInv.1.const_mul _,?_⟩
    rw [integral_const_mul,div_eq_mul_inv,mul_comm N]
    exact mul_le_mul_of_nonneg_left hInv.2 (inv_nonneg.mpr (sub_nonneg.mpr hab.le))
  rw [heA]
  refine ⟨(hY.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable,hPosA',?_,?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hAi (hPosA'.mono fun _ h => h.le),hM]
  · rw [← ofReal_integral_eq_lintegral_ofReal hInvA.1 (hPosA'.mono fun _ hw => inv_nonneg.mpr hw.le)]
    exact ENNReal.ofReal_le_ofReal hInvA.2

/-- A half-year cell with the published mean and inverse-factor bound
supplies the exact direct and inverse moments for the Gaussian score estimate. -/
theorem hestonHalfYearCellVariance_budgets
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {a b : ℝ} (hLength : b-a = 1/2) (Y : ℝ → Ω → ℝ)
    (hY : Measurable (Function.uncurry Y))
    (hPos : ∀ᵐ r ∂volume.restrict (Ioc a b), ∀ᵐ w ∂μ, 0 < Y r w)
    (hMean : ∀ᵐ r ∂volume.restrict (Ioc a b), Integrable (Y r) μ ∧ (∫ w, Y r w ∂μ) = 1/25)
    (hInverse : ∀ᵐ r ∂volume.restrict (Ioc a b),
      Integrable (fun w => (Y r w)⁻¹) μ ∧ (∫ w, (Y r w)⁻¹ ∂μ) ≤ 50) :
    let A (w : Ω) := ∫ r in a..b, Y r w
    Measurable A ∧ (∀ᵐ w ∂μ, 0 < A w) ∧
      (∫⁻ w, ENNReal.ofReal (A w) ∂μ) = ENNReal.ofReal (1/50) ∧
      (∫⁻ w, ENNReal.ofReal (A w)⁻¹ ∂μ) ≤ ENNReal.ofReal (2/(1/50)) := by
  have hab : a < b := by linarith only [hLength]
  simpa only [hLength,show (1/25 : ℝ)*(1/2) = 1/50 by norm_num,
    show (50 : ℝ)/(1/2) = 2/(1/50) by norm_num] using
    cirCellVariance_direct_and_inverse_moments μ hab Y hY hPos hMean hInverse

end DufetelleMath.MathematicalFinance
