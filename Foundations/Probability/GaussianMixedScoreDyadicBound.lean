import Foundations.Probability.GaussianMixedScoreCellProbability
import Foundations.Probability.GaussianScoreDyadicBands
import Mathlib.Analysis.SpecificLimits.Normed

/-! The global dyadic moment bound for an exponentially controlled score. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Probability

/-- The conditional Gaussian score budget sums over the two dyadic variance
families using the two first moments of the variance and its inverse. -/
theorem lintegral_gaussianMixedScore_dyadic_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SFinite μ] {A Z : Ω → ℝ} (hA : Measurable A) (hZ : Measurable Z)
    (hPos : ∀ᵐ ω ∂μ, 0 < A ω) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hDirect : (∫⁻ ω, ENNReal.ofReal (A ω) ∂μ) ≤ ENNReal.ofReal a₀)
    (hInverse : (∫⁻ ω, ENNReal.ofReal (A ω)⁻¹ ∂μ) ≤ ENNReal.ofReal (2/a₀))
    (hExp : ∀ x : ℝ, (∫⁻ ω, ENNReal.ofReal (Real.exp (x*Z ω-x^2*A ω/2)) ∂μ) ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp ((Z ω)^2/(8*A ω))) ∂μ) ≤
      ENNReal.ofReal ((3 : ℝ)^(1/4 : ℝ)*(1+Real.sqrt 2)/(1-(Real.sqrt 2)⁻¹)) := by
  let F (ω : Ω) := ENNReal.ofReal (Real.exp ((Z ω)^2/(8*A ω)))
  let C := (3 : ℝ)^(1/4 : ℝ)
  let r := (Real.sqrt 2)⁻¹
  let U (n : ℕ) := gaussianScoreVarianceBand A (a₀*2^n)
  let L (n : ℕ) := gaussianScoreVarianceBand A (a₀/2^(n+1))
  let B (n : ℕ) := U n ∪ L n
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hr₀ : 0 ≤ r := by dsimp only [r]; positivity
  have hr₁ : r < 1 := by
    have hs : 1 < Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact inv_lt_one_of_one_lt₀ hs
  have hNonneg : ∀ᵐ ω ∂μ, 0 ≤ A ω := hPos.mono fun _ h => h.le
  have hRoot (n : ℕ) : (1/(2^n : ℝ))^(1/2 : ℝ) = r^n := by
    rw [← Real.sqrt_eq_rpow,one_div,Real.sqrt_inv,Real.sqrt_eq_rpow,
      ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2),inv_pow,← Real.sqrt_eq_rpow]
  have hRoot₂ (n : ℕ) : (2/(2^n : ℝ))^(1/2 : ℝ) = Real.sqrt 2*r^n := by
    rw [show (2/(2^n : ℝ)) = 2*(1/2^n) by ring,← Real.sqrt_eq_rpow,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact congrArg (Real.sqrt 2 * ·) ((Real.sqrt_eq_rpow _).trans (hRoot n))
  have hUp (n : ℕ) : (∫⁻ ω in U n, F ω ∂μ) ≤ ENNReal.ofReal (C*r^n) := by
    have h := lintegral_scoreCell_half_le hA hZ hNonneg (show 0 < a₀*2^n by positivity) hExp
    have hm := ENNReal.rpow_le_rpow (measure_gaussianScoreVarianceBand_upper_le hA ha₀ hDirect n)
      (by norm_num : (0 : ℝ) ≤ 1/2)
    refine h.trans ((by gcongr : ENNReal.ofReal C*(μ (U n))^(1/2 : ℝ) ≤
      ENNReal.ofReal C*(ENNReal.ofReal (1/(2^n : ℝ)))^(1/2 : ℝ)).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (p := 1/2) (by positivity) (by norm_num),hRoot,← ENNReal.ofReal_mul hC]
  have hLow (n : ℕ) : (∫⁻ ω in L n, F ω ∂μ) ≤ ENNReal.ofReal (C*(Real.sqrt 2*r^n)) := by
    have h := lintegral_scoreCell_half_le hA hZ hNonneg (show 0 < a₀/2^(n+1) by positivity) hExp
    have hm := ENNReal.rpow_le_rpow (measure_gaussianScoreVarianceBand_lower_le hA ha₀ hInverse n)
      (by norm_num : (0 : ℝ) ≤ 1/2)
    refine h.trans ((by gcongr : ENNReal.ofReal C*(μ (L n))^(1/2 : ℝ) ≤
      ENNReal.ofReal C*(ENNReal.ofReal (2/(2^n : ℝ)))^(1/2 : ℝ)).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (p := 1/2) (by positivity) (by norm_num),hRoot₂,← ENNReal.ofReal_mul hC]
  have hEach (n : ℕ) : (∫⁻ ω in B n, F ω ∂μ) ≤ ENNReal.ofReal (C*(1+Real.sqrt 2)*r^n) :=
    (lintegral_union_le F (U n) (L n)).trans ((add_le_add (hUp n) (hLow n)).trans_eq (by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring))
  have hCover : {ω | 0 < A ω} ⊆ ⋃ n, B n := by
    intro ω hω
    rcases mem_gaussianScoreVarianceBand_upper_or_lower ha₀ ω hω with ⟨n,hn⟩ | ⟨n,hn⟩
    · exact mem_iUnion.mpr ⟨n,Or.inl hn⟩
    · exact mem_iUnion.mpr ⟨n,Or.inr hn⟩
  have hSum := (hasSum_geometric_of_lt_one hr₀ hr₁).mul_left (C*(1+Real.sqrt 2))
  change (∫⁻ ω, F ω ∂μ) ≤ ENNReal.ofReal (C*(1+Real.sqrt 2)/(1-r))
  calc
    _ = ∫⁻ ω in {ω | 0 < A ω}, F ω ∂μ := by
      have hFull : μ.restrict {ω | 0 < A ω} = μ :=
        Measure.restrict_eq_self_of_ae_mem (s := {ω | 0 < A ω}) hPos
      exact congrArg (fun m : Measure Ω => ∫⁻ ω, F ω ∂m) hFull.symm
    _ ≤ ∫⁻ ω in ⋃ n, B n, F ω ∂μ := lintegral_mono_set hCover
    _ ≤ ∑' n, ∫⁻ ω in B n, F ω ∂μ := lintegral_iUnion_le B F
    _ ≤ ∑' n, ENNReal.ofReal (C*(1+Real.sqrt 2)*r^n) := ENNReal.tsum_le_tsum hEach
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hSum.summable,hSum.tsum_eq]
      rw [div_eq_mul_inv]

end DufetelleMath.Probability
