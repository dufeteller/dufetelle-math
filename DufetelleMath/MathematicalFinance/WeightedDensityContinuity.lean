import DufetelleMath.MathematicalFinance.SmileGaussianMinorant

/-! Continuity in strike for the reference weighted Gaussian mixture.
The same dominating density supplies the bound at short maturities. -/

open Real MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

private theorem gaussianPDFReal_le_at_mean (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal m v x ≤ gaussianPDFReal 0 v 0 := by
  simp only [gaussianPDFReal_def,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_div,
    Real.exp_zero,mul_one]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

/-- If the conditional variance is bounded below by a positive
multiple of accumulated variance, the terminal-factor-weighted
Gaussian mixture has a continuous log-price density. Its
dominating envelope is integrable at each maturity. -/
theorem continuous_weighted_smileGaussianDensity {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {V A D sVar : Ω → ℝ}
    (hV : Measurable V) (hA : Measurable A) (hD : Measurable D) (hσ : Measurable sVar)
    (hV₂ : Integrable (fun ω => (V ω)^2) μ)
    (hA₀ : ∀ᵐ ω ∂μ, 0 < A ω) (hAinv : Integrable (fun ω => (A ω)⁻¹) μ)
    {c x₀ : ℝ} (hc : 0 < c) (hVar : ∀ᵐ ω ∂μ, c*A ω ≤ sVar ω) :
    Continuous (fun x => ∫ ω, V ω*
      gaussianPDFReal (x₀-A ω/2+D ω) (Real.toNNReal (sVar ω)) x ∂μ) := by
  let M := fun ω => |V ω| * gaussianPDFReal 0 (Real.toNNReal (sVar ω)) 0
  have hAbs : Measurable (fun ω => |V ω|) := continuous_abs.measurable.comp hV
  have hM : Integrable M μ := by
    have h := integrable_smile_weighted_gaussianDensity μ hAbs hA (hA.div_const 2) hσ
      (by simpa only [sq_abs] using hV₂) hA₀ hAinv (x := 0) (x₀ := 0) hc hVar
    simpa only [M,zero_sub,neg_add_cancel] using h
  refine continuous_of_dominated (F := fun x ω => V ω*
    gaussianPDFReal (x₀-A ω/2+D ω) (Real.toNNReal (sVar ω)) x) ?_ ?_ hM ?_
  · intro x
    have hm : Measurable (fun ω => x₀-A ω/2+D ω) :=
      (measurable_const.sub (hA.div_const 2)).add hD
    exact (hV.mul (measurable_uncurry_gaussianPDFReal.comp
      (hm.prodMk (hσ.real_toNNReal.prodMk measurable_const)))).aestronglyMeasurable
  · intro x
    apply ae_of_all
    intro ω
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (gaussianPDFReal_le_at_mean _ _ _) (abs_nonneg _)
  · apply ae_of_all
    intro ω
    simp only [gaussianPDFReal_def]
    fun_prop

/-- The weighted density is bounded at every strike by the
terminal-factor second moment and the first inverse moment of
integrated variance. The square-root inverse-time scaling follows
when the latter is bounded by a constant divided by maturity. -/
theorem abs_weighted_smileGaussianDensity_le_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {V A D sVar : Ω → ℝ}
    (hV : Measurable V) (hA : Measurable A) (hD : Measurable D) (hσ : Measurable sVar)
    (hV₂ : Integrable (fun ω => (V ω)^2) μ)
    (hA₀ : ∀ᵐ ω ∂μ, 0 < A ω) (hAinv : Integrable (fun ω => (A ω)⁻¹) μ)
    {c x₀ x : ℝ} (hc : 0 < c) (hVar : ∀ᵐ ω ∂μ, c*A ω ≤ sVar ω) :
    |∫ ω, V ω*gaussianPDFReal (x₀-A ω/2+D ω) (Real.toNNReal (sVar ω)) x ∂μ| ≤
      Real.sqrt (∫ ω, (V ω)^2 ∂μ)*
        Real.sqrt ((2*Real.pi*c)⁻¹*(∫ ω, (A ω)⁻¹ ∂μ)) := by
  let p := fun ω => gaussianPDFReal (x₀-A ω/2+D ω) (Real.toNNReal (sVar ω)) x
  let C := (2*Real.pi*c)⁻¹
  have hp : Measurable p := measurable_uncurry_gaussianPDFReal.comp
    (((measurable_const.sub (hA.div_const 2)).add hD).prodMk
      (hσ.real_toNNReal.prodMk measurable_const))
  have hBound : ∀ᵐ ω ∂μ, (p ω)^2 ≤ C*(A ω)⁻¹ := by
    filter_upwards [hVar,hA₀] with ω hω hA'
    have hsv := (mul_pos hc hA').trans_le hω
    have hP := pow_le_pow_left₀ (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_le_at_mean
      (x₀-A ω/2+D ω) (Real.toNNReal (sVar ω)) x) 2
    refine hP.trans ?_
    simp only [gaussianPDFReal_def,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),
      neg_zero,zero_div,Real.exp_zero,mul_one,Real.coe_toNNReal _ hsv.le,
      inv_pow,Real.sq_sqrt (show 0 ≤ 2*Real.pi*sVar ω by positivity),C]
    rw [← mul_inv,mul_assoc]
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hω (show 0 ≤ 2*Real.pi by positivity)]
  have hP₂ : Integrable (fun ω => (p ω)^2) μ :=
    (hAinv.const_mul C).mono' ((hp.pow_const 2).aestronglyMeasurable) (by
      filter_upwards [hBound] with _ h
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hVlp := (memLp_two_iff_integrable_sq hV.aestronglyMeasurable).2 hV₂
  have hPlp := (memLp_two_iff_integrable_sq hp.aestronglyMeasurable).2 hP₂
  have hConj : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hSchwarz := integral_mul_norm_le_Lp_mul_Lq hConj
    (by simpa only [ENNReal.ofReal_ofNat] using hVlp)
    (by simpa only [ENNReal.ofReal_ofNat] using hPlp)
  have h₂ :
      (∫ ω, (p ω)^2 ∂μ) ≤ C*(∫ ω, (A ω)⁻¹ ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hP₂ (hAinv.const_mul C) hBound
  change |∫ ω, V ω*p ω ∂μ| ≤ _
  calc
    _ ≤ ∫ ω, ‖V ω‖*‖p ω‖ ∂μ := by
      simpa only [Real.norm_eq_abs,norm_mul] using norm_integral_le_integral_norm (fun ω => V ω*p ω)
    _ ≤ Real.sqrt (∫ ω, (V ω)^2 ∂μ)*Real.sqrt (∫ ω, (p ω)^2 ∂μ) := by
      simpa only [Real.norm_eq_abs,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow] using hSchwarz
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _)

end DufetelleMath.MathematicalFinance
