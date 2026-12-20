import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianGarding
import DufetelleMath.MathematicalFinance.CIRStationaryLocalPricePathEquiv

/-! The compensated zero-trace local evolution is invertible in both physical bands. -/

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The compensated physical local forms yield zero-trace evolution inverses in either band weight. -/
theorem exists_cirCompensatedGaussianLocalInverse {b ν rate ξ : ℝ}
    (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {a T : ℝ} (j : ℝ) (heavy : Bool) (hT : 0 ≤ T)
      [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
      [∀ heavy : Bool, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
      (ha : 0 < a), a ≤ a₀ →
        let A := ContinuousMap.const (Icc (0 : ℝ) T)
          (cirBoundedPriceCoefficient j (BoundedContinuousFunction.const ℝ a))
        let D := cirBoundedPriceCoefficientPath j (cirGaussianCompensatedDriftPath (T := T) ha.le hb)
        let ρ := cirGaussianCompensatedCorrelationPath (T := T) ha.le hb ν ξ (ν/rate)
        let C := cirBoundedPriceCoefficientPath j (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
        let L := cirBoundedPriceCoefficientPath j (cirGaussianCompensatedOperatorPriceScorePath (T := T) ha.le hb j)
        let Q := cirBoundedPriceCoefficientPath j (cirGaussianCompensatedReactionPath (T := T) ha.le hb)
        let μ := cirEnergyMeasure ν rate j heavy
        let J := hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ 0)
        let lift := cirBochnerPriceCoefficientWeight hν hr j heavy hT
        let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j heavy hT
        (zeroTraceEvolutionOfClass J (cirBochnerTranslatedSpatialForm hν hr ξ j heavy false
          (lift A) (lift D) (lift C) (lift L) σ (lift Q) 0)).IsInvertible := by
  let h := exists_cirCompensatedGaussianGarding hb hν hr hξ
  let a₀ := h.choose
  refine ⟨a₀,h.choose_spec.1,?_⟩
  intro a T j heavy hT hLight hWeights ha ha₁ A D ρ C L Q μ J lift σ
  have hG := (@h.choose_spec.2 a T j hT hLight hWeights ha ha₁).2 heavy
  obtain ⟨κ,β,hκ,hβ,hG₀⟩ := hG
  let M := 1+‖A‖+‖D‖+‖C‖+‖L‖+‖Q‖
  have hM : 1 ≤ M := by
    dsimp only [M]
    linarith only [norm_nonneg A,norm_nonneg D,norm_nonneg C,norm_nonneg L,norm_nonneg Q]
  have hA (t : Icc (0 : ℝ) T) : ‖A t‖ ≤ M := by
    refine (ContinuousMap.norm_coe_le_norm A t).trans ?_
    dsimp only [M]
    linarith [norm_nonneg D,norm_nonneg C,norm_nonneg L,norm_nonneg Q]
  have hD (t : Icc (0 : ℝ) T) : ‖D t‖ ≤ M := by
    refine (ContinuousMap.norm_coe_le_norm D t).trans ?_
    dsimp only [M]
    linarith [norm_nonneg A,norm_nonneg C,norm_nonneg L,norm_nonneg Q]
  have hC (t : Icc (0 : ℝ) T) : ‖C t‖ ≤ M := by
    refine (ContinuousMap.norm_coe_le_norm C t).trans ?_
    dsimp only [M]
    linarith [norm_nonneg A,norm_nonneg D,norm_nonneg L,norm_nonneg Q]
  have hL (t : Icc (0 : ℝ) T) : ‖L t‖ ≤ M := by
    refine (ContinuousMap.norm_coe_le_norm L t).trans ?_
    dsimp only [M]
    linarith [norm_nonneg A,norm_nonneg D,norm_nonneg C,norm_nonneg Q]
  have hQ (t : Icc (0 : ℝ) T) : ‖Q t‖ ≤ M := by
    refine (ContinuousMap.norm_coe_le_norm Q t).trans ?_
    dsimp only [M]
    linarith [norm_nonneg A,norm_nonneg D,norm_nonneg C,norm_nonneg L]
  have hB (t : Icc (0 : ℝ) T) : ‖(A t,D t,C t)‖ ≤ M := max_le (hA t) (max_le (hD t) (hC t))
  exact (cirStationaryLocalPricePathInverse_uniform_bound hν hr ξ j heavy hT le_rfl
    A D C L Q hκ hβ hM hB hL hQ hG₀).1

end DufetelleMath.MathematicalFinance
