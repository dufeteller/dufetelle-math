import Foundations.Analysis.AbsoluteFourierPayoffTail
import Foundations.Analysis.FourierIncrementTail

/-! Published geometric truncation applied to the price of a bounded payoff. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace DufetelleMath.Analysis

/-- The retained square of two increment frequencies. -/
def twoFixingIncrementFrequencySquare (N : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(N : ℤ)) N ×ˢ Finset.Icc (-(N : ℤ)) N

/-- Membership of the frequency square is the coordinatewise absolute-value test. -/
theorem notMem_twoFixingIncrementFrequencySquare (N : ℕ) (p : ℤ × ℤ) :
    p ∉ twoFixingIncrementFrequencySquare N ↔ N < p.1.natAbs ∨ N < p.2.natAbs := by
  simp only [twoFixingIncrementFrequencySquare,Finset.mem_product,Finset.mem_Icc]
  omega

/-- A bounded price payoff integrated against the absolute Fourier density
has the published square truncation bound on increment frequencies. -/
theorem ofReal_norm_twoFixingFourierPriceTail_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (f : Ω → ℂ) (hf : Measurable f) (hB : ∀ x, ‖f x‖ ≤ 2)
    (χ : ℤ × ℤ → Ω → ℂ) (hχ : ∀ k, Measurable (χ k)) (hNorm : ∀ k x, ‖χ k x‖ ≤ 1)
    (c : ℤ × ℤ → ℂ) (hc : Summable (fun k => ‖c k‖)) {p : Ω → ℂ}
    (hp : ∀ᵐ x ∂μ, p x = ∑' k, c k*χ k x)
    (q C : ℝ≥0∞) (hCoeff : ∀ k, ENNReal.ofReal ‖c k‖ ≤ C^2*q^(k.1.natAbs+k.2.natAbs)) (N : ℕ) :
    let s := twoFixingIncrementFrequencySquare N
    ENNReal.ofReal ‖(∫ x, f x*p x ∂μ)-∑ k ∈ s, c k*(∫ x, f x*χ k x ∂μ)‖ ≤
      8*C^2*(1+q)*q^(N+1)*((1-q)⁻¹)^2 := by
  intro s
  have hTail : ‖(∫ x, f x*p x ∂μ)-∑ k ∈ s, c k*(∫ x, f x*χ k x ∂μ)‖ ≤
      2*(∑' k : {k : ℤ × ℤ // k ∉ s}, ‖c k.val‖) := by
    simpa only [probReal_univ,mul_one] using norm_fourierPayoff_sub_finset_le f hf hB χ hχ hNorm c hc hp s
  refine (ENNReal.ofReal_le_ofReal hTail).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hc.comp_injective Subtype.val_injective),
    show ENNReal.ofReal (2 : ℝ) = 2 by norm_num,← ENNReal.tsum_mul_left]
  let g (k : ℤ × ℤ) := if N < k.1.natAbs ∨ N < k.2.natAbs then 2*C^2*q^(k.1.natAbs+k.2.natAbs) else 0
  calc
    _ ≤ ∑' k : {k : ℤ × ℤ // k ∉ s}, g k.val := by
      apply ENNReal.tsum_le_tsum
      intro k
      have hk := (notMem_twoFixingIncrementFrequencySquare N k.val).mp k.prop
      change 2*ENNReal.ofReal ‖c k.val‖ ≤ if N < k.val.1.natAbs ∨ N < k.val.2.natAbs then
        2*C^2*q^(k.val.1.natAbs+k.val.2.natAbs) else 0
      rw [ite_eq_left hk,mul_assoc]
      exact mul_le_mul_right (hCoeff k.val) 2
    _ ≤ ∑' k, g k := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective g
    _ ≤ _ := tsum_twoFixing_increment_geometric_tail q C N

end DufetelleMath.Analysis
