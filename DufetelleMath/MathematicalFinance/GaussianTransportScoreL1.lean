import DufetelleMath.MathematicalFinance.NonlinearGaussianTransportScores
import DufetelleMath.MathematicalFinance.ConditionalGaussianPathScores
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! L¹ bounds on the Gaussian weights of nonlinear terminal transports. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The standard Gaussian integration-by-parts weight is integrable
under an L² input budget and an L¹ slope budget. -/
theorem gaussianIntegrationByPartsWeight_L1_bound
    {b b' : ℝ → ℝ} (hb : MemLp b 2 (gaussianReal 0 1)) (hb' : Integrable b' (gaussianReal 0 1)) :
    let μ := gaussianReal 0 1
    let S := fun g => gaussianIntegrationByPartsWeight g (b g) (b' g)
    Integrable S μ ∧ (∫ g,|S g| ∂μ) ≤ Real.sqrt (∫ g,(b g)^2 ∂μ)+(∫ g,|b' g| ∂μ) := by
  intro μ S
  have hG : MemLp (fun x : ℝ => x) 2 μ := memLp_id_gaussianReal 2
  have hMul : Integrable (fun g => g*b g) μ := hG.integrable_mul hb
  have hI : Integrable S μ := hMul.sub hb'
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (ae_of_all μ (fun g => abs_nonneg g)) (ae_of_all μ (fun g => abs_nonneg (b g)))
    (by rw [ENNReal.ofReal_ofNat]; exact hG.abs) (by rw [ENNReal.ofReal_ofNat]; exact hb.abs)
  have hC : (∫ g, |g*b g| ∂μ) ≤ Real.sqrt (∫ g,(b g)^2 ∂μ) := by
    have hMoment : (∫ g : ℝ,g^2 ∂μ) = 1 := standardNormal_score_moments.2.1
    simpa only [abs_mul,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow,hMoment,Real.sqrt_one,one_mul] using hCS
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ g,|g*b g|+|b' g| ∂μ := integral_mono hI.abs (hMul.abs.add hb'.abs)
      (fun g => abs_sub (g*b g) (b' g))
    _ = (∫ g,|g*b g| ∂μ)+(∫ g,|b' g| ∂μ) := integral_add hMul.abs hb'.abs
    _ ≤ _ := add_le_add hC le_rfl

/-- The relative transport score is estimated under the physical Gaussian
coordinate before multiplying by a bounded terminal payoff. -/
theorem abs_integral_gaussianTransportDensity_score_payoff_le
    (F : ℝ ≃o ℝ) (J : ℝ → ℝ) (hF : ∀ x, HasDerivAt F (J x) x) (hJ : ∀ x, 0 < J x)
    {b b' : ℝ → ℝ} (hb : MemLp b 2 (gaussianReal 0 1)) (hb' : Integrable b' (gaussianReal 0 1))
    {payoff : ℝ → ℝ} (hPay : Measurable payoff) {B : ℝ} (hB₀ : 0 ≤ B) (hB : ∀ x, |payoff x| ≤ B) :
    let μ := gaussianReal 0 1
    let S := fun g => gaussianIntegrationByPartsWeight g (b g) (b' g)
    |∫ r,gaussianTransportDensity (F.symm r) (J (F.symm r))*S (F.symm r)*payoff r| ≤
      B*(Real.sqrt (∫ g,(b g)^2 ∂μ)+(∫ g,|b' g| ∂μ)) := by
  intro μ S
  obtain ⟨hS,hBnd⟩ := gaussianIntegrationByPartsWeight_L1_bound hb hb'
  let f := fun g => S g*payoff (F g)
  have hEq : (∫ r,gaussianTransportDensity (F.symm r) (J (F.symm r))*S (F.symm r)*payoff r) =
      ∫ g,f g ∂μ := by
    simp_rw [mul_assoc]
    rw [← integral_gaussian_terminal_transport F J hF hJ (fun r => S (F.symm r)*payoff r)]
    exact integral_congr_ae (ae_of_all _ (fun g => by simp only [f,F.symm_apply_apply]))
  rw [hEq,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ g,‖f g‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ g,B*|S g| ∂μ := by
      have hDom (g : ℝ) : ‖f g‖ ≤ B*|S g| := by
        rw [show f g = _ from rfl,Real.norm_eq_abs,abs_mul,mul_comm B]
        exact mul_le_mul_of_nonneg_left (hB (F g)) (abs_nonneg _)
      have hf : Integrable f μ := (hS.abs.const_mul B).mono'
        (hS.aestronglyMeasurable.mul (hPay.comp F.continuous.measurable).aestronglyMeasurable)
        (ae_of_all _ hDom)
      exact integral_mono hf.norm (hS.abs.const_mul B) hDom
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hBnd hB₀

end DufetelleMath.MathematicalFinance
