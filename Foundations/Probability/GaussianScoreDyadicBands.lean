import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-! Dyadic variance bands and their probabilities from two first moments. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Probability

private theorem measure_ge_le_of_lintegral_ofReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) {c B : ℝ} (hc : 0 < c)
    (hB : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ ENNReal.ofReal B) :
    μ {ω | c ≤ f ω} ≤ ENNReal.ofReal (B/c) := by
  let G (ω : Ω) := ENNReal.ofReal (f ω)
  have he : {ω | c ≤ f ω} = {ω | ENNReal.ofReal c ≤ G ω} := by
    ext ω
    change c ≤ f ω ↔ ENNReal.ofReal c ≤ ENNReal.ofReal (f ω)
    refine ⟨ENNReal.ofReal_le_ofReal, fun h => ?_⟩
    have hPos : 0 < f ω := ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hc).trans_le h)
    exact (ENNReal.ofReal_le_ofReal_iff hPos.le).mp h
  rw [he,ENNReal.ofReal_div_of_pos hc]
  exact (meas_ge_le_lintegral_div (hf.ennreal_ofReal.aemeasurable)
    (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right hB _)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A variance band at scale `d` has lower endpoint `d` and upper endpoint `2*d`. -/
def gaussianScoreVarianceBand (A : Ω → ℝ) (d : ℝ) : Set Ω := {ω | d ≤ A ω ∧ A ω ≤ 2*d}

/-- The upper dyadic bands satisfy the Markov estimate from the direct variance moment. -/
theorem measure_gaussianScoreVarianceBand_upper_le {μ : Measure Ω} {A : Ω → ℝ}
    (hA : Measurable A) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hB : (∫⁻ ω, ENNReal.ofReal (A ω) ∂μ) ≤ ENNReal.ofReal a₀) (n : ℕ) :
    μ (gaussianScoreVarianceBand A (a₀*2^n)) ≤ ENNReal.ofReal (1/(2^n : ℝ)) := by
  have hPos : 0 < a₀*2^n := by positivity
  calc
    _ ≤ μ {ω | a₀*2^n ≤ A ω} := measure_mono fun _ hw => hw.1
    _ ≤ ENNReal.ofReal (a₀/(a₀*2^n)) := measure_ge_le_of_lintegral_ofReal hA hPos hB
    _ = _ := congrArg ENNReal.ofReal (by field_simp [ha₀.ne'])

/-- The lower dyadic bands satisfy the Markov estimate from the inverse variance moment. -/
theorem measure_gaussianScoreVarianceBand_lower_le {μ : Measure Ω} {A : Ω → ℝ}
    (hA : Measurable A) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hB : (∫⁻ ω, ENNReal.ofReal (A ω)⁻¹ ∂μ) ≤ ENNReal.ofReal (2/a₀)) (n : ℕ) :
    μ (gaussianScoreVarianceBand A (a₀/2^(n+1))) ≤ ENNReal.ofReal (2/(2^n : ℝ)) := by
  have hK : 0 < (2 : ℝ)^n := by positivity
  have hPos : 0 < (2 : ℝ)^n/a₀ := div_pos hK ha₀
  have hSet : gaussianScoreVarianceBand A (a₀/2^(n+1)) ⊆ {ω | 2^n/a₀ ≤ (A ω)⁻¹} := by
    intro ω hω
    have hLower : 0 < A ω := (show 0 < a₀/2^(n+1) by positivity).trans_le hω.1
    have hE : 2*(a₀/2^(n+1)) = a₀/2^n := by rw [pow_succ]; field_simp
    have hUpper : A ω ≤ a₀/2^n := hω.2.trans_eq hE
    have hInv := inv_anti₀ hLower hUpper
    exact (inv_div _ _).symm.le.trans hInv
  calc
    _ ≤ μ {ω | 2^n/a₀ ≤ (A ω)⁻¹} := measure_mono hSet
    _ ≤ ENNReal.ofReal ((2/a₀)/(2^n/a₀)) := measure_ge_le_of_lintegral_ofReal hA.inv hPos hB
    _ = _ := congrArg ENNReal.ofReal (by field_simp [ha₀.ne',hK.ne'])

omit [MeasurableSpace Ω] in
/-- The two dyadic families cover every positive variance. -/
theorem mem_gaussianScoreVarianceBand_upper_or_lower {A : Ω → ℝ} {a₀ : ℝ}
    (ha₀ : 0 < a₀) (ω : Ω) (hω : 0 < A ω) :
    (∃ n : ℕ, ω ∈ gaussianScoreVarianceBand A (a₀*2^n)) ∨
      (∃ n : ℕ, ω ∈ gaussianScoreVarianceBand A (a₀/2^(n+1))) := by
  rcases le_total a₀ (A ω) with hl | hu
  · have hNorm : 1 ≤ A ω/a₀ := (one_le_div ha₀).mpr hl
    obtain ⟨n,h₀,h₁⟩ := exists_nat_pow_near hNorm (by norm_num : (1 : ℝ) < 2)
    refine Or.inl ⟨n,?_,?_⟩
    · exact (mul_comm a₀ ((2 : ℝ)^n)).le.trans ((le_div_iff₀ ha₀).mp h₀)
    · have h := (div_lt_iff₀ ha₀).mp h₁
      calc
        A ω ≤ (2 : ℝ)^(n+1)*a₀ := h.le
        _ = 2*(a₀*2^n) := by rw [pow_succ]; ring
  · have hNorm : 1 ≤ a₀/A ω := (one_le_div hω).mpr hu
    obtain ⟨n,h₀,h₁⟩ := exists_nat_pow_near hNorm (by norm_num : (1 : ℝ) < 2)
    refine Or.inr ⟨n,?_,?_⟩
    · apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ)^(n+1))).2
      exact ((div_lt_iff₀ hω).mp h₁).le.trans_eq (mul_comm _ _)
    · rw [show 2*(a₀/2^(n+1)) = a₀/2^n by rw [pow_succ]; field_simp]
      exact (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).le.trans ((le_div_iff₀ hω).mp h₀))

end DufetelleMath.Probability
