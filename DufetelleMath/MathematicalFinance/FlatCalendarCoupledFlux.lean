import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Coupled test and exponential expansion estimates for flat calendar perturbations. -/

open MeasureTheory
open scoped ENNReal NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The error from evaluating a Lipschitz localized flux test at two
coupled log-spots is controlled by their L² difference and the L²
budget of the mark. -/
theorem abs_integral_coupled_lipschitz_test_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (V X Y : Ω → ℝ) (hV : MemLp V 2 μ) (hX : AEStronglyMeasurable X μ)
    (hY : AEStronglyMeasurable Y μ) (hΔ : MemLp (X-Y) 2 μ)
    (φ : ℝ → ℝ) {L : ℝ≥0} (hφ : LipschitzWith L φ) :
    |∫ w, V w * (φ (X w)-φ (Y w)) ∂μ| ≤
      (L:ℝ) * ((∫ w, (V w)^2 ∂μ)^(1/2:ℝ) * (∫ w, (X w-Y w)^2 ∂μ)^(1/2:ℝ)) := by
  let B := fun w => (L:ℝ) * (‖V w‖ * ‖(X-Y) w‖)
  have hB : Integrable B μ := (hV.norm.integrable_mul hΔ.norm).const_mul _
  have hBound (w : Ω) : |V w * (φ (X w)-φ (Y w))| ≤ B w := by
    rw [abs_mul]
    have hLip := hφ.dist_le_mul (X w) (Y w)
    rw [Real.dist_eq,Real.dist_eq] at hLip
    have h := mul_le_mul_of_nonneg_left hLip (abs_nonneg (V w))
    simpa only [B,Real.norm_eq_abs,Pi.sub_apply,mul_left_comm] using h
  have hM : AEStronglyMeasurable (fun w => V w * (φ (X w)-φ (Y w))) μ :=
    hV.aestronglyMeasurable.mul ((hφ.continuous.comp_aestronglyMeasurable hX).sub
      (hφ.continuous.comp_aestronglyMeasurable hY))
  have hI : Integrable (fun w => V w * (φ (X w)-φ (Y w))) μ :=
    hB.mono' hM (ae_of_all _ fun w => by rw [Real.norm_eq_abs]; exact hBound w)
  refine (abs_integral_le_integral_abs).trans ((integral_mono hI.abs hB hBound).trans ?_)
  have hCS := integral_mul_norm_le_Lp_mul_Lq
    (show (2:ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (show MemLp V (ENNReal.ofReal 2) μ by simpa using hV)
    (show MemLp (X-Y) (ENNReal.ofReal 2) μ by simpa using hΔ)
  simp only [B,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  simpa [Real.norm_eq_abs,sq_abs] using hCS

/-- Uniform quadratic expansion of the marked flat leverage increment
against an integrable signed weight. The profile bound is measurable
under the same law as the mark. -/
theorem abs_integral_weighted_exp_sub_linear_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W ψ : Ω → ℝ) (hW : Integrable W μ) (hψ : AEStronglyMeasurable ψ μ)
    {B t : ℝ} (hBound : ∀ᵐ w ∂μ, |ψ w| ≤ B)
    (ht : |t| * B ≤ 1) :
    |(∫ w, W w * (Real.exp (t*ψ w)-1) ∂μ)
      - t * (∫ w, W w * ψ w ∂μ)| ≤ (|t| * B)^2 * ∫ w, |W w| ∂μ := by
  let D := fun w => Real.exp (t*ψ w)-1-t*ψ w
  have hD (w : Ω) (hw : |ψ w| ≤ B) : |D w| ≤ (|t| * B)^2 := by
    have hF : |t*ψ w| ≤ |t| * B := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    have hExp := Real.norm_exp_sub_one_sub_id_le (show ‖t*ψ w‖ ≤ 1 from hF.trans ht)
    exact hExp.trans (pow_le_pow_left₀ (abs_nonneg _) hF 2)
  have hM : AEStronglyMeasurable D μ :=
    ((Real.continuous_exp.comp_aestronglyMeasurable (hψ.const_mul t)).sub
      aestronglyMeasurable_const).sub (hψ.const_mul t)
  have hLin : Integrable (fun w => W w * ψ w) μ := by
    apply (hW.abs.const_mul B).mono' (hW.aestronglyMeasurable.mul hψ)
    filter_upwards [hBound] with w hw
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,mul_comm B]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have hDom : ∀ᵐ w ∂μ, |W w * D w| ≤ (|t| * B)^2 * |W w| := by
    filter_upwards [hBound] with w hw
    rw [abs_mul,mul_comm ((|t| * B)^2)]
    exact mul_le_mul_of_nonneg_left (hD w hw) (abs_nonneg _)
  have hBig := hW.abs.const_mul ((|t| * B)^2)
  have hDiff : Integrable (fun w => W w * D w) μ :=
    hBig.mono' (hW.aestronglyMeasurable.mul hM)
      (hDom.mono fun w hw => by rw [Real.norm_eq_abs]; exact hw)
  have hExp : Integrable (fun w => W w*(Real.exp (t*ψ w)-1)) μ := by
    have h := hDiff.add (hLin.const_mul t)
    refine h.congr (ae_of_all _ fun w => ?_)
    change W w*D w + t*(W w*ψ w) = _
    dsimp only [D]
    ring
  have hId : (∫ w, W w * (Real.exp (t*ψ w)-1) ∂μ) - t * (∫ w, W w * ψ w ∂μ) =
      ∫ w, W w * D w ∂μ := by
    rw [← integral_const_mul,← integral_sub hExp (hLin.const_mul t)]
    exact integral_congr_ae (ae_of_all _ fun w => by dsimp [D]; ring)
  rw [hId]
  exact abs_integral_le_integral_abs.trans
    ((integral_mono_ae hDiff.abs hBig hDom).trans_eq (integral_const_mul _ _))

end DufetelleMath.MathematicalFinance
