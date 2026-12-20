import Foundations.Analysis.AbsoluteSummableSeriesTail
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! Fourier price series for bounded payoffs against an absolutely summable density. -/

open Filter MeasureTheory Set

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace DufetelleMath.Analysis

/-- A bounded measurable payoff may be integrated against the absolutely
summable density series, including at a discontinuity of the payoff. -/
theorem hasSum_fourierPayoff_of_absolute_density
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : Ω → ℂ) (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (χ : ι → Ω → ℂ) (hχ : ∀ k, Measurable (χ k)) (hNorm : ∀ k x, ‖χ k x‖ ≤ 1)
    (c : ι → ℂ) (hc : Summable (fun k => ‖c k‖)) {p : Ω → ℂ}
    (hp : ∀ᵐ x ∂μ, p x = ∑' k, c k*χ k x) :
    HasSum (fun k => c k*(∫ x, f x*χ k x ∂μ)) (∫ x, f x*p x ∂μ) := by
  let F (k : ι) (x : Ω) := c k*(f x*χ k x)
  have hFG (k : ι) (x : Ω) : ‖F k x‖ ≤ ‖c k‖*B := by
    rw [show F k x = c k*(f x*χ k x) from rfl,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (hB x) (hNorm k x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))).trans_eq (mul_one _))
      (norm_nonneg _)
  have hFi (k : ι) : Integrable (F k) μ := (integrable_const (‖c k‖*B)).mono'
    (measurable_const.mul (hf.mul (hχ k))).aestronglyMeasurable (ae_of_all _ (hFG k))
  have hSum : Summable (fun k => ∫ x, ‖F k x‖ ∂μ) := by
    apply Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (f := fun k => ‖c k‖*(B*μ.real univ)) _ (hc.mul_right (B*μ.real univ))
    intro k
    refine (integral_mono (hFi k).norm (integrable_const (‖c k‖*B)) (hFG k)).trans_eq ?_
    rw [integral_const,smul_eq_mul]
    ring
  have hFn : (fun x => ∑' k, F k x) =ᵐ[μ] (fun x => f x*p x) := by
    filter_upwards [hp] with x hx
    rw [hx,← tsum_mul_left]
    exact tsum_congr fun k => by dsimp only [F]; ring
  have h := hasSum_integral_of_summable_integral_norm hFi hSum
  rw [integral_congr_ae hFn] at h
  simpa only [F,integral_const_mul] using h

/-- Truncating the price series on any finite set incurs at most the
coefficient tail times the payoff bound and the reference mass. -/
theorem norm_fourierPayoff_sub_finset_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : Ω → ℂ) (hf : Measurable f) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B)
    (χ : ι → Ω → ℂ) (hχ : ∀ k, Measurable (χ k)) (hNorm : ∀ k x, ‖χ k x‖ ≤ 1)
    (c : ι → ℂ) (hc : Summable (fun k => ‖c k‖)) {p : Ω → ℂ}
    (hp : ∀ᵐ x ∂μ, p x = ∑' k, c k*χ k x) (s : Finset ι) :
    ‖(∫ x, f x*p x ∂μ)-∑ k ∈ s, c k*(∫ x, f x*χ k x ∂μ)‖ ≤
      (B*μ.real univ)*(∑' (k : {k // k ∉ s}), ‖c k.val‖) := by
  classical
  let P (k : ι) := c k*(∫ x, f x*χ k x ∂μ)
  have hP : HasSum P (∫ x, f x*p x ∂μ) := hasSum_fourierPayoff_of_absolute_density f hf hB χ hχ hNorm c hc hp
  have hPoint (k : ι) (x : Ω) : ‖f x*χ k x‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_mul (hB x) (hNorm k x) (norm_nonneg _) ((norm_nonneg _).trans (hB x))).trans_eq (mul_one _)
  have hBud (k : ι) : ‖P k‖ ≤ (B*μ.real univ)*‖c k‖ := by
    have hi : Integrable (fun x => f x*χ k x) μ :=
      (integrable_const B).mono' (hf.mul (hχ k)).aestronglyMeasurable (ae_of_all _ (hPoint k))
    have hb : ‖∫ x, f x*χ k x ∂μ‖ ≤ B*μ.real univ := by
      refine (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm (integrable_const B) (hPoint k)).trans_eq ?_)
      rw [integral_const,smul_eq_mul,mul_comm]
    rw [show ‖P k‖ = ‖c k‖*‖∫ x, f x*χ k x ∂μ‖ from norm_mul _ _]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (mul_comm _ _)
  let b := B*μ.real univ
  have hSumBud : Summable (fun k => b*‖c k‖) := hc.mul_left b
  have hTail := norm_hasSum_sub_finset_le hP s hSumBud hBud
  have hScale : (∑' k : {k // k ∉ s}, b*‖c k.val‖) = b*(∑' k : {k // k ∉ s}, ‖c k.val‖) := tsum_mul_left
  exact hTail.trans_eq hScale

end DufetelleMath.Analysis
