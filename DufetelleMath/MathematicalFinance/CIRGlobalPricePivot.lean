import Foundations.Analysis.UniformBandMassSummation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.L2Space

/-! Summation of uniformly local CIR pivot energy in the physical price reference. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- Summing the local factor energies gives the physical reference-pivot
energy bound when the logarithmic price density is Lipschitz. -/
theorem cirPhysicalPricePivot_lintegral_le_of_band_bound
    (q : ℝ → ℝ) (hq : Measurable q) (hpos : ∀ x, 0 < q x)
    {L : ℝ≥0} (hlog : LipschitzWith L (Real.log ∘ q))
    (hQ : (∫⁻ x, ENNReal.ofReal (q x)) ≠ ∞)
    (γ : Measure ℝ) [SFinite γ] (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) {B : ℝ≥0∞}
    (hB : ∀ k : ℤ, (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), ∫⁻ y, F (x,y) ∂γ) ≤ B) :
    let Q := volume.withDensity (ENNReal.ofReal ∘ q)
    (∫⁻ z, F z ∂Q.prod γ) ≤ ENNReal.ofReal (Real.exp L)*B*(∫⁻ x, ENNReal.ofReal (q x)) := by
  intro Q
  let _ : IsFiniteMeasure Q := isFiniteMeasure_withDensity hQ
  rw [lintegral_prod F hF.aemeasurable]
  change (∫⁻ x, ∫⁻ y, F (x,y) ∂γ ∂volume.withDensity (ENNReal.ofReal ∘ q)) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul volume (f := ENNReal.ofReal ∘ q)
    hq.ennreal_ofReal hF.lintegral_prod_right']
  refine lintegral_weighted_le_of_uniform_unit_band_mass (fun x => ENNReal.ofReal (q x))
    (fun x => ∫⁻ y, F (x,y) ∂γ) ENNReal.ofReal_ne_top hQ ?_ hB
  intro k x hx y hy
  have hd : dist x y ≤ 1 := by
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [hx.1,hy.2],by linarith [hx.2,hy.1]⟩
  have hD := (hlog.dist_le_mul x y).trans
    ((mul_le_mul_of_nonneg_left hd L.coe_nonneg).trans_eq (mul_one _))
  rw [Real.dist_eq,Function.comp_apply,Function.comp_apply] at hD
  have he : Real.log (q x) ≤ (L : ℝ)+Real.log (q y) := by
    linarith only [(le_abs_self (Real.log (q x)-Real.log (q y))).trans hD]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    q x = Real.exp (Real.log (q x)) := (Real.exp_log (hpos x)).symm
    _ ≤ Real.exp ((L : ℝ)+Real.log (q y)) := Real.exp_le_exp.mpr he
    _ = _ := by rw [Real.exp_add,Real.exp_log (hpos y)]

/-- A common square-integrable band budget gives a genuine global
reference-pivot representative for the state. -/
theorem memLp_cirPhysicalPricePivot_of_band_bound
    (q : ℝ → ℝ) (hq : Measurable q) (hpos : ∀ x, 0 < q x)
    {L : ℝ≥0} (hlog : LipschitzWith L (Real.log ∘ q))
    (hQ : (∫⁻ x, ENNReal.ofReal (q x)) ≠ ∞)
    (γ : Measure ℝ) [SFinite γ] (u : ℝ × ℝ → ℝ) (hu : Measurable u) {B : ℝ≥0∞}
    (hB₀ : B ≠ ∞)
    (hB : ∀ k : ℤ, (∫⁻ x in Ico (k : ℝ) ((k : ℝ)+1), ∫⁻ y, ENNReal.ofReal ((u (x,y))^2) ∂γ) ≤ B) :
    MemLp u 2 ((volume.withDensity (ENNReal.ofReal ∘ q)).prod γ) := by
  let F (z : ℝ × ℝ) := ENNReal.ofReal ((u z)^2)
  have hF : Measurable F := (hu.pow_const 2).ennreal_ofReal
  have hsum := cirPhysicalPricePivot_lintegral_le_of_band_bound q hq hpos hlog hQ γ F hF hB
  have hfin := hsum.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB₀.lt_top) hQ.lt_top)
  apply (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).mpr
  exact ⟨(hu.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => sq_nonneg _)).mpr hfin⟩

end DufetelleMath.MathematicalFinance
