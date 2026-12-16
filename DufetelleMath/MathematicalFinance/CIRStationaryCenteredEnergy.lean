import Foundations.Analysis.SingularBoundaryTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Foundations.Probability.GammaHardy
import LSV.CenteredRawFisherCoercivity

/-! The centered price dissipation at the stationary CIR factor. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

open scoped ENNReal Topology

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Probability

/-- The centered CIR price direction controls the raw weighted energy
with the coefficient ((ν-1)/ν), determined by the exact inverse
moment of the stationary gamma factor. -/
theorem cirStationary_centered_price_energy {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (f : ℝ → ℝ) (hf : MemLp f 2 (gammaMeasure ν rate))
    (hF : (∫ y, f y ∂gammaMeasure ν rate) = 0) :
    let μ := gammaMeasure ν rate
    let m := fun y => rate*y/ν
    let k := ∫ y, m y*f y ∂μ
    Integrable (fun y => m y*(f y-k)^2) μ →
    Integrable (fun y => m y*(f y)^2) μ ∧
      ((ν-1)/ν)*(∫ y, m y*(f y)^2 ∂μ) ≤ ∫ y, m y*(f y-k)^2 ∂μ := by
  intro μ m k hE
  have hν₀ : 0 < ν := by linarith
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure hν₀ hr
  have hmPos : ∀ᵐ y ∂μ, 0 < m y := by
    apply Filter.Eventually.mono (p := fun y : ℝ => 0 < y) _
      (fun y hy => div_pos (mul_pos hr hy) hν₀)
    rw [ae_iff]
    simp only [not_lt]
    change (gammaMeasure ν rate) (Iic 0) = 0
    rw [gammaMeasure,withDensity_apply _ measurableSet_Iic]
    calc
      _ = ∫⁻ _ : ℝ in Iic 0, (0:ℝ≥0∞) :=
        setLIntegral_congr_fun measurableSet_Iic (fun y hy => by
          rcases lt_or_eq_of_le (show y ≤ 0 from hy) with hn | he
          · exact gammaPDF_of_neg hn
          · subst y
            rw [gammaPDF_of_nonneg le_rfl,Real.zero_rpow (show ν-1 ≠ 0 by linarith),mul_zero,
              zero_mul,ENNReal.ofReal_zero])
      _ = _ := by simp
  have hM : MemLp m 2 μ := by
    have i₂ : Integrable (fun y : ℝ => y^2) μ := by
      simpa only [Real.rpow_two] using
        (integrable_gammaMeasure_rpow (a := ν) (r := rate) (t := 2) hν₀ hr (by positivity))
    have hi : MemLp id 2 μ := (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr i₂
    have he : m = fun y => (rate/ν)*y := funext (fun y => by dsimp only [m]; ring)
    rw [he]
    exact hi.const_mul _
  have hInv : Integrable (fun y => (m y)⁻¹) μ := by
    have h := integrable_gammaMeasure_rpow (a := ν) (r := rate) (t := -1) hν₀ hr (by linarith)
    rw [show (fun y => (m y)⁻¹) = fun y => (ν/rate)*y⁻¹ from by
      funext y
      dsimp only [m]
      simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
      ring]
    exact (by simpa only [Real.rpow_neg_one] using h.const_mul (ν/rate))
  obtain ⟨hMean,_,hI⟩ := gammaMeasure_normalizedFactor_moments hν hr
  have h := LSV.centered_raw_fisher_bound m f hmPos (hM.integrable (by norm_num)) hInv
    (hf.integrable (by norm_num)) (hM.integrable_mul hf) hMean hF hE
  refine ⟨h.1,?_⟩
  have hB := h.2
  change _ ≤ (∫ y, (m y)⁻¹ ∂gammaMeasure ν rate)*_ at hB
  rw [hI] at hB
  let X := ∫ y, m y*(f y)^2 ∂μ
  let Y := ∫ y, m y*(f y-k)^2 ∂μ
  change X ≤ (ν/(ν-1))*Y at hB
  change ((ν-1)/ν)*X ≤ Y
  apply le_of_mul_le_mul_left ?_ (show 0 < ν from hν₀)
  have hp : 0 < ν-1 := by linarith
  have h := mul_le_mul_of_nonneg_left hB hp.le
  calc
    _ = (ν-1)*X := by field_simp
    _ ≤ (ν-1)*(ν/(ν-1)*Y) := h
    _ = _ := by field_simp [hp.ne']

/-- The positive gamma density is integrable as a Lebesgue density. -/
private theorem integrable_gammaPDFReal {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) :
    Integrable (gammaPDFReal ν rate) volume := by
  let : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure hν hr
  have h : Integrable (fun _ : ℝ => (1 : ℝ)) (gammaMeasure ν rate) := integrable_const _
  change Integrable _ (volume.withDensity (fun y => ENNReal.ofReal (gammaPDFReal ν rate y))) at h
  simpa only [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hν hr _), smul_eq_mul, mul_one] using
    (integrable_withDensity_iff_integrable_smul' (measurable_gammaPDFReal ν rate).ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp h

/-- The two local gamma energy terms control the derivative of the
diffusion flux, and weighted mass integrability forces its zero trace. -/
theorem tendsto_zero_cir_diffusion_flux_of_energy
    {ν rate T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hT : 0 < T)
    {f fy : ℝ → ℝ} (hf : Measurable f) (hfy : Measurable fy)
    (hDerivative : ∀ y ∈ Ioc 0 T, HasDerivAt f (fy y) y)
    (hEnergy : IntegrableOn (fun y => gammaPDFReal ν rate y * (f y)^2) (Ioo 0 T))
    (hGrad : IntegrableOn (fun y => gammaPDFReal ν rate y * (y * (fy y)^2)) (Ioo 0 T)) :
    Tendsto (fun y => y * gammaPDFReal ν rate y * f y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let π := gammaPDFReal ν rate
  have hπ : Measurable π := measurable_gammaPDFReal ν rate
  have hπ₀ (y : ℝ) : 0 ≤ π y := gammaPDFReal_nonneg hν hr y
  have hp : IntegrableOn π (Ioo 0 T) := (integrable_gammaPDFReal hν hr).integrableOn
  have hlinear (z : ℝ) : ‖z‖ ≤ 1 + z^2 := by
    rw [Real.norm_eq_abs]
    have hb := sq_nonneg (|z| - 1 / 2)
    rw [sub_sq, sq_abs] at hb
    linarith
  have hfInt : IntegrableOn (fun y => π y * f y) (Ioo 0 T) := by
    refine (hp.add hEnergy).mono' (hπ.mul hf).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun y => by
      rw [norm_mul, Real.norm_eq_abs (π y), abs_of_nonneg (hπ₀ y)]
      change π y * ‖f y‖ ≤ π y + π y * (f y)^2
      rw [← mul_one_add]
      exact mul_le_mul_of_nonneg_left (hlinear _) (hπ₀ _))
  have hpf : IntegrableOn (fun y => (ν - rate*y) * (π y * f y)) (Ioo 0 T) := by
    refine (hfInt.norm.const_mul (|ν| + |rate| * T)).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [norm_mul, Real.norm_eq_abs (ν - rate*y)]
    change |ν - rate*y| * ‖π y * f y‖ ≤ (|ν| + |rate| * T) * ‖π y * f y‖
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have habs : |ν - rate*y| ≤ |ν| + |rate*y| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le ν (rate*y)
    rw [abs_mul, abs_of_pos hy.1] at habs
    exact habs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy.2.le (abs_nonneg _)))
  have hpy : IntegrableOn (fun y => π y * y) (Ioo 0 T) := by
    refine (hp.const_mul T).mono' (hπ.mul measurable_id).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hπ₀ y), abs_of_pos hy.1]
    exact (mul_le_mul_of_nonneg_left hy.2.le (hπ₀ y)).trans_eq (mul_comm _ _)
  have hyInt : IntegrableOn (fun y => y * π y * fy y) (Ioo 0 T) := by
    refine (hpy.add hGrad).mono' ((measurable_id.mul hπ).mul hfy).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    rw [norm_mul, Real.norm_eq_abs (y * π y), abs_of_nonneg (mul_nonneg hy.1.le (hπ₀ y))]
    have h := mul_le_mul_of_nonneg_left (hlinear (fy y)) (mul_nonneg hy.1.le (hπ₀ y))
    convert h using 1
    simp only [Pi.add_apply]
    change π y * y + π y * (y * fy y ^ 2) = _
    ring
  let flux y := y * π y * f y
  let gradient y := (ν - rate*y) * (π y * f y) + y * π y * fy y
  have hI : IntervalIntegrable gradient volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 (hpf.add hyInt)
  have hd (y : ℝ) (hy : y ∈ Ioc 0 T) : HasDerivAt flux (gradient y) y := by
    have h := (DufetelleMath.Probability.hasDerivAt_mul_gammaPDFReal_interior ν rate y hy.1).fun_mul
      (hDerivative y hy)
    exact h.congr_deriv (by dsimp [gradient, π]; ring)
  have hbalance (x : ℝ) (hx : x ∈ Ioc 0 T) : flux x = flux T - ∫ y in x..T, gradient y := by
    have hint : IntervalIntegrable gradient volume x T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hx.2).2
        ((hpf.add hyInt).mono_set (Ioo_subset_Ioo_left hx.1.le))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      (fun y hy => (hd y ⟨hx.1.trans_le hy.1, hy.2⟩).continuousAt.continuousWithinAt)
      (fun y hy => hd y ⟨hx.1.trans hy.1, hy.2.le⟩) hint
    rw [h, sub_sub_cancel]
  have hquot : IntegrableOn (fun y => flux y / y) (Ioo 0 T) := by
    refine hfInt.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    dsimp [flux]
    field_simp [hy.1.ne']
  exact Analysis.tendsto_zero_of_integrable_flux_div hT hI hbalance hquot

end DufetelleMath.MathematicalFinance
