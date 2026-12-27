/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianLiftedPriceEnvelope
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianGarding
import DufetelleMath.MathematicalFinance.CIRFullLightPricePathUniformInverse

/-! The compensated complete light evolution is invertible on the original marginal pair. -/

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3700000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The compensated physical reference yields an inverse for the complete light evolution,
including the unprojected price marginal. -/
theorem exists_cirCompensatedGaussianFullLightInverse {b ν rate ξ : ℝ}
    (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {a T : ℝ} (j : ℝ) (hT : 0 ≤ T)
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
        let lift := cirLightBochnerPriceCoefficient hν hr j hT
        (cirFullLightEvolution hν hr ξ j (lift A) (lift D) (lift C) (lift L) (lift Q)).IsInvertible := by
  let hG := exists_cirCompensatedGaussianGarding hb hν hr hξ
  let hE := exists_cirCompensatedGaussianLiftedPriceEnvelope hb hν hξ hr
  let aG := hG.choose
  let aE := hE.choose
  let M := hE.choose_spec.choose
  have hEnv := hE.choose_spec.choose_spec
  let a₀ := min aG aE
  refine ⟨a₀,lt_min hG.choose_spec.1 hEnv.1,?_⟩
  intro a T j hT hLight hWeights ha ha₀ A D ρ C L Q lift
  have hGa : a ≤ aG := ha₀.trans (min_le_left _ _)
  have hEa : a ≤ aE := ha₀.trans (min_le_right _ _)
  have hG' := (@hG.choose_spec.2 a T j hT hLight hWeights ha hGa).1
  have hB := @hEnv.2.2 a T ha hEa j
  have hM : 0 ≤ M := zero_le_one.trans hEnv.2.1
  have hN (t : Icc (0 : ℝ) T) : ‖(A t,D t,C t)‖ ≤ M :=
    max_le ((ContinuousMap.norm_coe_le_norm A t).trans hB.1)
      (max_le ((ContinuousMap.norm_coe_le_norm D t).trans hB.2.1)
        ((ContinuousMap.norm_coe_le_norm C t).trans hB.2.2.1))
  have hL (t : Icc (0 : ℝ) T) : ‖L t‖ ≤ M := (ContinuousMap.norm_coe_le_norm L t).trans hB.2.2.2.1
  have hQ (t : Icc (0 : ℝ) T) : ‖Q t‖ ≤ M := (ContinuousMap.norm_coe_le_norm Q t).trans hB.2.2.2.2.1
  have hA (t : Icc (0 : ℝ) T) : ∀ᵐ x ∂(volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)),
      a ≤ A t x := hB.2.2.2.2.2
  obtain ⟨κ,β,hκ,hβ,hG₀⟩ := hG'
  have hK₀ := norm_cirLocalHorizontalFluxCoefficientMap_uniform_le hν hr j false
  have hK₁ := norm_cirLinearizedHorizontalFluxCoefficientMap_uniform_le hν hr j false
  have he := exists_cirFullLightPricePathInverse_uniform_bound hν hr ξ j hT le_rfl A D C L Q
    ha hκ hβ hM hK₀ hK₁ hA hN hL hQ hG₀
  exact ⟨he.choose,he.choose_spec.1⟩

end DufetelleMath.MathematicalFinance
