import Foundations.Analysis.IntegratedTaylorRemainder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integrated Taylor estimates for bounded payoffs under density variations. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.Analysis

/-- A bounded measurable payoff multiplies the integrated density
Taylor budget by its uniform bound. -/
theorem abs_integral_mul_taylor_remainder_le
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (p d e : ℝ → X → ℝ) (hPint : ∀ t, Integrable (p t) μ)
    {payoff : X → ℝ} (hPay : Measurable payoff) {B M : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ x, |payoff x| ≤ B) :
    let ν := volume.restrict (Ioc (0 : ℝ) 1)
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      HasDerivAt (fun s => p s x) (d t x) t ∧ HasDerivAt (fun s => d s x) (e t x) t) →
    (∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => p t x) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => d t x) 0 1) →
    Integrable (d 0) μ → Measurable (Function.uncurry e) →
    (∀ᵐ t ∂ν, Integrable (e t) μ ∧ (∫ x,|e t x| ∂μ) ≤ M) →
    |(∫ x,payoff x*p 1 x ∂μ)-(∫ x,payoff x*p 0 x ∂μ)-(∫ x,payoff x*d 0 x ∂μ)| ≤ B*M/2 := by
  intro ν hDeriv hAC hD₀ hEM hBound
  let G₀ := fun t x => payoff x*p t x
  let G₁ := fun t x => payoff x*d t x
  let G₂ := fun t x => payoff x*e t x
  have hM (t : ℝ) : Integrable (G₀ t) μ := by
    have hm := hPint t
    apply (hm.norm.const_mul B).mono' (hPay.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact ae_of_all _ (fun x => by
      change ‖payoff x*p t x‖ ≤ B*‖p t x‖
      rw [norm_mul,Real.norm_eq_abs (payoff x)]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  have hG₁ : Integrable (G₁ 0) μ := by
    apply (hD₀.norm.const_mul B).mono' (hPay.aestronglyMeasurable.mul hD₀.aestronglyMeasurable)
    exact ae_of_all _ (fun x => by
      change ‖payoff x*(d 0 x)‖ ≤ B*‖d 0 x‖
      rw [norm_mul,Real.norm_eq_abs (payoff x)]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  have hMS : Measurable (Function.uncurry G₂) := (hPay.comp measurable_snd).mul hEM
  have hSlice : ∀ᵐ t ∂ν, Integrable (G₂ t) μ ∧ (∫ x,|G₂ t x| ∂μ) ≤ B*M := by
    filter_upwards [hBound] with t ht
    have hDom (x : X) : ‖G₂ t x‖ ≤ B*‖e t x‖ := by
      change ‖payoff x*(e t x)‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs (payoff x)]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
    have hZ : Integrable (G₂ t) μ := (ht.1.norm.const_mul B).mono'
      (hPay.aestronglyMeasurable.mul ht.1.aestronglyMeasurable) (ae_of_all _ hDom)
    refine ⟨hZ,?_⟩
    have hv := integral_mono hZ.norm (ht.1.norm.const_mul B) hDom
    simp only [Real.norm_eq_abs,integral_const_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left ht.2 hB₀)
  have hG₂ : Integrable (Function.uncurry G₂) (ν.prod μ) := by
    apply (integrable_prod_iff hMS.aestronglyMeasurable).mpr
    refine ⟨hSlice.mono (fun _ h => h.1),?_⟩
    apply (integrable_const (B*M)).mono' hMS.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hSlice] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact ht.2
  have hPath : ∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => G₀ t x) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => G₁ t x) 0 1 ∧
      (deriv (fun t => G₀ t x) =ᵐ[ν] fun t => G₁ t x) ∧
      (deriv (fun t => G₁ t x) =ᵐ[ν] fun t => G₂ t x) := by
    filter_upwards [hAC] with x hx
    refine ⟨hx.1.const_mul _,hx.2.const_mul _,?_ ,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
      exact ((hDeriv t ⟨ht.1.le,ht.2⟩ x).1.const_mul (payoff x)).deriv
    · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
      exact ((hDeriv t ⟨ht.1.le,ht.2⟩ x).2.const_mul (payoff x)).deriv
  exact abs_integral_taylor_remainder_le μ G₀ G₁ G₂ (hM 0) (hM 1) hG₁ hG₂ hPath
    (hSlice.mono (fun _ h => h.2))


/-- A probability family expressed by a density has a bounded Borel price
Taylor remainder controlled by the L¹ budget of its second variation. -/
theorem abs_borel_expectation_taylor_remainder_of_density
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (law : ℝ → Measure X) [∀ t, IsProbabilityMeasure (law t)]
    (p d e : ℝ → X → ℝ) (hp : ∀ t, Measurable (p t)) (hp₀ : ∀ t x, 0 ≤ p t x)
    (hLaw : ∀ t, law t = μ.withDensity (fun x => ENNReal.ofReal (p t x)))
    {payoff : X → ℝ} (hPay : Measurable payoff) {B M : ℝ} (hB₀ : 0 ≤ B)
    (hB : ∀ x, |payoff x| ≤ B) :
    let ν := volume.restrict (Ioc (0 : ℝ) 1)
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      HasDerivAt (fun s => p s x) (d t x) t ∧ HasDerivAt (fun s => d s x) (e t x) t) →
    (∀ᵐ x ∂μ, AbsolutelyContinuousOnInterval (fun t => p t x) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => d t x) 0 1) →
    Integrable (d 0) μ → Measurable (Function.uncurry e) →
    (∀ᵐ t ∂ν, Integrable (e t) μ ∧ (∫ x,|e t x| ∂μ) ≤ M) →
    |(∫ x,payoff x ∂law 1)-(∫ x,payoff x ∂law 0)-(∫ x,payoff x*d 0 x ∂μ)| ≤ B*M/2 := by
  intro ν hDeriv hAC hD₀ hEM hBound
  have hId (t : ℝ) (g : X → ℝ) :
      (∫ x,g x ∂law t) = ∫ x,g x*p t x ∂μ := by
    rw [hLaw t,integral_withDensity_eq_integral_toReal_smul ((hp t).ennreal_ofReal)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) g]
    simp only [ENNReal.toReal_ofReal (hp₀ t _),smul_eq_mul,mul_comm]
  have hPint (t : ℝ) : Integrable (p t) μ := by
    have h := hId t (fun _ => 1)
    simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at h
    by_contra hN
    rw [integral_undef hN] at h
    exact one_ne_zero h
  rw [hId,hId]
  exact abs_integral_mul_taylor_remainder_le μ p d e hPint hPay hB₀ hB hDeriv hAC hD₀ hEM hBound

end DufetelleMath.Analysis
