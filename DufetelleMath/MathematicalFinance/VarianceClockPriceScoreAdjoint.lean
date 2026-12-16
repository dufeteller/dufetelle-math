import DufetelleMath.MathematicalFinance.VarianceClockBackwardAdjoint
import Foundations.Analysis.OrderedIntegralRemainder

/-! Conversion of a linear price score into a variance-clock height adjoint. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A linear score price response with its calendar L² bound and a
quadratic local price remainder gives a Fréchet differential and a
unique L² height sensitivity. -/
theorem exists_varianceClock_height_price_adjoint_of_linear_scores {T : ℝ} :
    let I := Icc (0 : ℝ) T
    let ν := varianceClockTimeMeasure T
    let P := C(I,ℝ)
    ∀ (price : P → ℝ) (u : P) (scorePrice : P →ₗ[ℝ] ℝ)
      {C₀ C₁ : ℝ}, 0 ≤ C₀ → 0 ≤ C₁ →
      (∀ k, ‖scorePrice k‖ ≤ C₀*‖ContinuousMap.toLp 2 ν ℝ k‖) →
      (∀ᶠ k in 𝓝 (0 : P), |price (u+k)-price u-scorePrice k| ≤ C₁*‖k‖^2) →
      ∃ DP : P →L[ℝ] ℝ, (∀ k, DP k = scorePrice k) ∧ HasFDerivAt price DP u ∧
        ∃! p : Lp ℝ 2 ν, ‖p‖ ≤ C₀ ∧ ∀ k, scorePrice k = ∫ t,p t*k t ∂ν := by
  intro I ν P price u scorePrice C₀ C₁ hC₀ hC₁ hL₂ hRem
  let j : P →L[ℝ] Lp ℝ 2 ν := ContinuousMap.toLp 2 ν ℝ
  have hBound (k : P) : ‖scorePrice k‖ ≤ (C₀*‖j‖)*‖k‖ := by
    exact (hL₂ k).trans ((mul_le_mul_of_nonneg_left (j.le_opNorm k) hC₀).trans_eq (by ring))
  let DP := scorePrice.mkContinuous (C₀*‖j‖) hBound
  have hDP (k : P) : DP k = scorePrice k := rfl
  have hD : HasFDerivAt price DP u := DufetelleMath.Analysis.hasFDerivAt_of_quadratic_remainder
    price DP u hC₁ (by simpa only [hDP,Real.norm_eq_abs] using hRem)
  refine ⟨DP,hDP,hD,?_⟩
  have hDual := DufetelleMath.MeasureTheory.existsUnique_L2_adjoint_of_continuousMap_bound
    ν DP hC₀ (by simpa only [hDP] using hL₂)
  simpa only [hDP] using hDual

end DufetelleMath.MathematicalFinance
