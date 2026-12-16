import DufetelleMath.MathematicalFinance.NonlinearGaussianTransportScores
import Foundations.Analysis.IntegratedTaylorRemainder

/-! Integrated Taylor remainder for bounded Borel payoffs of nonlinear Gaussian transports. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace DufetelleMath.MathematicalFinance

/-- A nonlinear terminal Gaussian transport has the bounded Borel price
Taylor bound when its relative scores have the stated L¹ estimates. -/
theorem abs_gaussianTransport_borel_payoff_taylor_remainder_le
    (F : ℝ → ℝ ≃o ℝ) (J : ℝ → ℝ → ℝ) (hF : ∀ t x, HasDerivAt (F t) (J t x) x)
    (hJ : ∀ t x, 0 < J t x)
    {payoff : ℝ → ℝ} (hPay : Measurable payoff) {B M : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B)
    (S T : ℝ → ℝ → ℝ) :
    let p := fun t x => gaussianTransportDensity ((F t).symm x) (J t ((F t).symm x))
    let ν := volume.restrict (Ioc (0 : ℝ) 1)
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      HasDerivAt (fun s => p s x) (p t x*S t x) t ∧
      HasDerivAt (fun s => p s x*S s x) (p t x*T t x) t) →
    (∀ᵐ x : ℝ ∂volume, AbsolutelyContinuousOnInterval (fun t => p t x) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => p t x*S t x) 0 1) →
    Integrable (fun x => p 0 x*S 0 x) volume →
    Measurable (fun z : ℝ × ℝ => p z.1 z.2*T z.1 z.2) →
    (∀ᵐ t ∂ν, Integrable (fun x => p t x*T t x) volume ∧ (∫ x,|p t x*T t x|) ≤ M) →
    |(∫ g,payoff (F 1 g) ∂gaussianReal 0 1)-(∫ g,payoff (F 0 g) ∂gaussianReal 0 1)-
      (∫ x,payoff x*(p 0 x*S 0 x))| ≤ B*M/2 := by
  intro p ν hDeriv hAC hD₀ hEM hBound
  let G₀ := fun t x => payoff x*p t x
  let G₁ := fun t x => payoff x*(p t x*S t x)
  let G₂ := fun t x => payoff x*(p t x*T t x)
  have hPint (t : ℝ) : Integrable (p t) volume := by
    have h := integral_gaussian_terminal_transport (F t) (J t) (hF t) (hJ t) (fun _ => 1)
    have he : (∫ x,p t x) = (1 : ℝ) := by simpa only [p,mul_one,integral_const,probReal_univ,smul_eq_mul,one_mul] using h.symm
    by_contra hn
    rw [integral_undef hn] at he
    exact zero_ne_one he
  have hM (t : ℝ) : Integrable (G₀ t) volume := by
    have hm := hPint t
    apply (hm.norm.const_mul B).mono' (hPay.aestronglyMeasurable.mul hm.aestronglyMeasurable)
    exact ae_of_all _ (fun x => by
      change ‖payoff x*p t x‖ ≤ B*‖p t x‖
      rw [norm_mul,Real.norm_eq_abs (payoff x)]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  have hG₁ : Integrable (G₁ 0) volume := by
    apply (hD₀.norm.const_mul B).mono' (hPay.aestronglyMeasurable.mul hD₀.aestronglyMeasurable)
    exact ae_of_all _ (fun x => by
      change ‖payoff x*(p 0 x*S 0 x)‖ ≤ B*‖p 0 x*S 0 x‖
      rw [norm_mul,Real.norm_eq_abs (payoff x)]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _))
  have hMS : Measurable (Function.uncurry G₂) := (hPay.comp measurable_snd).mul hEM
  have hSlice : ∀ᵐ t ∂ν, Integrable (G₂ t) volume ∧ (∫ x,|G₂ t x|) ≤ B*M := by
    filter_upwards [hBound] with t ht
    have hDom (x : ℝ) : ‖G₂ t x‖ ≤ B*‖p t x*T t x‖ := by
      change ‖payoff x*(p t x*T t x)‖ ≤ _
      rw [norm_mul,Real.norm_eq_abs (payoff x)]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
    have hZ : Integrable (G₂ t) volume := (ht.1.norm.const_mul B).mono'
      (hPay.aestronglyMeasurable.mul ht.1.aestronglyMeasurable) (ae_of_all _ hDom)
    refine ⟨hZ,?_⟩
    have hv := integral_mono hZ.norm (ht.1.norm.const_mul B) hDom
    simp only [Real.norm_eq_abs,integral_const_mul] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left ht.2 hB₀)
  have hG₂ : Integrable (Function.uncurry G₂) (ν.prod volume) := by
    apply (integrable_prod_iff hMS.aestronglyMeasurable).mpr
    refine ⟨hSlice.mono (fun _ h => h.1),?_⟩
    apply (integrable_const (B*M)).mono' hMS.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hSlice] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact ht.2
  have hPath : ∀ᵐ x : ℝ ∂volume, AbsolutelyContinuousOnInterval (fun t => G₀ t x) 0 1 ∧
      AbsolutelyContinuousOnInterval (fun t => G₁ t x) 0 1 ∧
      (deriv (fun t => G₀ t x) =ᵐ[ν] fun t => G₁ t x) ∧
      (deriv (fun t => G₁ t x) =ᵐ[ν] fun t => G₂ t x) := by
    filter_upwards [hAC] with x hx
    refine ⟨hx.1.const_mul _,hx.2.const_mul _,?_ ,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
      exact ((hDeriv t ⟨ht.1.le,ht.2⟩ x).1.const_mul (payoff x)).deriv
    · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with t ht
      exact ((hDeriv t ⟨ht.1.le,ht.2⟩ x).2.const_mul (payoff x)).deriv
  have hIntEq (t : ℝ) : (∫ g,payoff (F t g) ∂gaussianReal 0 1) = ∫ x,G₀ t x := by
    convert integral_gaussian_terminal_transport (F t) (J t) (hF t) (hJ t) payoff using 1
    simp only [G₀,p,mul_comm]
  rw [hIntEq,hIntEq]
  exact Analysis.abs_integral_taylor_remainder_le volume G₀ G₁ G₂ (hM 0) (hM 1) hG₁ hG₂ hPath
    (hSlice.mono (fun _ h => h.2))

end DufetelleMath.MathematicalFinance
