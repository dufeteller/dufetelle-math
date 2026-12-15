import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Marginal moment and tail bounds for periodizing the spot and forward
return payoffs. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.Probability

/-- Two marginal exponential moments control the moment of their log
difference at half the order. The inputs may be dependent. -/
theorem lintegral_exp_half_log_difference_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (r : ℝ) (M : ℝ≥0∞)
    (hx : (∫⁻ ω, ENNReal.ofReal (Real.exp (r*X ω)) ∂μ) ≤ M)
    (hy : (∫⁻ ω, ENNReal.ofReal (Real.exp (-r*Y ω)) ∂μ) ≤ M) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (r/2*(X ω-Y ω))) ∂μ) ≤ M := by
  let f := fun ω => ENNReal.ofReal (Real.exp (r/2*X ω))
  let g := fun ω => ENNReal.ofReal (Real.exp (-(r/2)*Y ω))
  have hf : Measurable f := ((hX.const_mul _).exp).ennreal_ofReal
  have hg : Measurable g := ((hY.const_mul _).exp).ennreal_ofReal
  have hC : Real.HolderConjugate 2 2 := ⟨by norm_num,by norm_num,by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hC hf.aemeasurable hg.aemeasurable
  have hF (ω : Ω) : f ω^(2:ℝ) = ENNReal.ofReal (Real.exp (r*X ω)) := by
    dsimp only [f]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),← Real.exp_mul]
    congr 2
    ring
  have hG (ω : Ω) : g ω^(2:ℝ) = ENNReal.ofReal (Real.exp (-r*Y ω)) := by
    dsimp only [g]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) (by norm_num),← Real.exp_mul]
    congr 2
    ring
  have hFG (ω : Ω) : (f*g) ω = ENNReal.ofReal (Real.exp (r/2*(X ω-Y ω))) := by
    dsimp only [Pi.mul_apply,f,g]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
    congr 2
    ring
  simp_rw [hF,hG,hFG] at h
  refine h.trans ((mul_le_mul (ENNReal.rpow_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/2))
    (ENNReal.rpow_le_rpow hy (by norm_num : (0:ℝ) ≤ 1/2)) zero_le zero_le).trans_eq ?_)
  rw [← pow_two,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num

/-- A two-sided moment budget gives a two-sided tail bound at the
periodization threshold. -/
theorem measure_abs_log_exceeds_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {Z : Ω → ℝ}
    (hZ : Measurable Z) {r : ℝ} (hr : 0 ≤ r) (L : ℝ) (M : ℝ≥0∞)
    (hPlus : (∫⁻ ω, ENNReal.ofReal (Real.exp (r*Z ω)) ∂μ) ≤ M)
    (hMinus : (∫⁻ ω, ENNReal.ofReal (Real.exp (-r*Z ω)) ∂μ) ≤ M) :
    μ {ω | L < |Z ω|} ≤ 2*M*ENNReal.ofReal (Real.exp (-r*L)) := by
  let a := ENNReal.ofReal (Real.exp (r*L))
  have ha : a ≠ 0 := by
    dsimp only [a]
    exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have haTop : a ≠ ∞ := ENNReal.ofReal_ne_top
  have ha' : a⁻¹ = ENNReal.ofReal (Real.exp (-r*L)) := by
    dsimp only [a]
    rw [show -r*L = -(r*L) by ring,Real.exp_neg,ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
  have hOne {T : Ω → ℝ} (hT : Measurable T)
      (hBudget : (∫⁻ ω, ENNReal.ofReal (Real.exp (r*T ω)) ∂μ) ≤ M) :
      μ {ω | L < T ω} ≤ M*a⁻¹ := by
    let F := fun ω => ENNReal.ofReal (Real.exp (r*T ω))
    have hF : Measurable F := ((hT.const_mul _).exp).ennreal_ofReal
    have hs : {ω | L < T ω} ⊆ {ω | a ≤ F ω} := by
      intro ω hω
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le hr))
    refine (measure_mono hs).trans ((meas_ge_le_lintegral_div hF.aemeasurable ha haTop).trans ?_)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hBudget zero_le
  have hZMinus : (∫⁻ ω, ENNReal.ofReal (Real.exp (r*(-Z ω))) ∂μ) ≤ M := by
    simpa only [mul_neg,neg_mul] using hMinus
  have hs : {ω | L < |Z ω|} = {ω | L < Z ω} ∪ {ω | L < -Z ω} := by
    ext ω
    simp [abs_eq_max_neg,lt_max_iff]
  rw [hs,← ha',two_mul,add_mul]
  exact (measure_union_le _ _).trans (add_le_add (hOne hZ hPlus) (hOne hZ.neg hZMinus))

/-- Two integrable payoffs that coincide inside the Fourier period have
expectations within the payoff discrepancy times the two-sided tail
budget. The payoffs may have jumps. -/
theorem abs_integral_periodization_error_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] {Z : Ω → ℝ}
    (hZ : Measurable Z) {r : ℝ} (hr : 0 ≤ r) (L : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hPlus : (∫⁻ ω, ENNReal.ofReal (Real.exp (r*Z ω)) ∂μ) ≤ ENNReal.ofReal M)
    (hMinus : (∫⁻ ω, ENNReal.ofReal (Real.exp (-r*Z ω)) ∂μ) ≤ ENNReal.ofReal M)
    {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) {C : ℝ} (hC : 0 ≤ C)
    (hAgree : ∀ ω, |Z ω| ≤ L → f ω = g ω) (hBound : ∀ ω, |f ω-g ω| ≤ C) :
    |(∫ ω, f ω ∂μ)-(∫ ω, g ω ∂μ)| ≤ 2*C*M*Real.exp (-r*L) := by
  let E := {ω | L < |Z ω|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (continuous_abs.measurable.comp hZ)
  have hTail := measure_abs_log_exceeds_le μ hZ hr L (ENNReal.ofReal M) hPlus hMinus
  have hTail' : μ.real E ≤ 2*M*Real.exp (-r*L) := by
    have hh := ENNReal.toReal_mono (by finiteness) hTail
    simpa only [E,Measure.real,ENNReal.toReal_mul,ENNReal.toReal_ofReal hM,
      ENNReal.toReal_ofReal (Real.exp_nonneg _),ENNReal.toReal_ofNat] using hh
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ ω, ‖f ω-g ω‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω, E.indicator (fun _ => C) ω ∂μ := by
      apply integral_mono (hf.sub hg).norm ((integrable_const C).indicator hE)
      intro ω
      change ‖f ω-g ω‖ ≤ E.indicator (fun _ => C) ω
      rw [Real.norm_eq_abs]
      by_cases h : ω ∈ E
      · rw [indicator_of_mem h]
        exact hBound ω
      · rw [indicator_of_notMem h,hAgree ω (le_of_not_gt h),sub_self,abs_zero]
    _ = μ.real E*C := by rw [integral_indicator_const C hE,smul_eq_mul]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right hTail' hC
      exact hh.trans_eq (by ring)

end DufetelleMath.Probability
