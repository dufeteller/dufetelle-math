/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianGardingInputs
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceGarding

/-! Simultaneous physical Gårding estimates at the compensated Gaussian reference. -/

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 3700000

namespace DufetelleMath.MathematicalFinance

/-- The compensated physical reference satisfies the centered light estimate and both local estimates
for all price centers and horizons under one positive variance cap. -/
theorem exists_cirCompensatedGaussianGarding {b ν rate ξ : ℝ}
    (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {a T : ℝ} (j : ℝ) (_hT : 0 ≤ T)
      [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
      [∀ heavy : Bool, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
      (ha : 0 < a), a ≤ a₀ →
        let D := cirGaussianCompensatedDriftPath (T := T) ha.le hb
        let ρ := cirGaussianCompensatedCorrelationPath (T := T) ha.le hb ν ξ (ν/rate)
        let ℓ := cirGaussianCompensatedOperatorPriceScorePath (T := T) ha.le hb j
        let q := cirGaussianCompensatedReactionPath (T := T) ha.le hb
        let A₀ := cirBoundedPriceCoefficient j (BoundedContinuousFunction.const ℝ a)
        let d := cirBoundedPriceCoefficientPath j D
        let c := cirBoundedPriceCoefficientPath j (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
        let L := cirBoundedPriceCoefficientPath j ℓ
        let Q := cirBoundedPriceCoefficientPath j q
        let μ (heavy : Bool) := cirEnergyMeasure ν rate j heavy
        let P (heavy : Bool) := cirPriceCoefficientLiftWeight hν hr j heavy
        let W := cirLightPriceCoefficientLift hν hr j
        (∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧ ∀ t (u : cirClosedEnergyGraph ν rate (μ false)),
          cirClosedEnergyMarginal hν hr j false u = 0 →
          κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false (W A₀) (W (d t)) (W (c t)) (W (L t)) 0 (W (Q t)) u u +
            β*‖cirClosedEnergyGraph_component ν rate (μ false) 0 u‖^2) ∧
        ∀ heavy : Bool, ∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧ ∀ t (u : cirClosedEnergyGraph ν rate (μ heavy)),
          κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy (P heavy A₀) (P heavy (d t)) (P heavy (c t))
            (P heavy (L t)) (cirStationaryVerticalTestScoreClass (rate := rate) hν j heavy) (P heavy (Q t)) u u +
            β*‖cirClosedEnergyGraph_component ν rate (μ heavy) 0 u‖^2 := by
  obtain ⟨a₀,D₀,R₀,Q₀,ha₀,ha₀₁,hD₀,hR₀,hQ₀,hCap,hInputs⟩ :=
    exists_cirCompensatedGaussianGardingInputs hb hν hξ hr
  refine ⟨a₀,ha₀,?_⟩
  intro a T j hT _ _ ha ha₁ D ρ ℓ q A₀ d c L Q μ P W
  let I := Icc (0 : ℝ) T
  have haB : a ≤ 1 := ha₁.trans ha₀₁
  have hL₀ : 0 ≤ b+1 := by have := zero_le_one.trans hb; positivity
  have hR : (0 : ℝ) ≤ 1/2 := by norm_num
  have hR₁ : (1 : ℝ)/2 < 1 := by norm_num
  have hD (t : I) : ContDiff ℝ 1 (D t) :=
    (contDiff_cirGaussianCompensatedDriftPath ha.le hb t).of_le (by norm_num)
  have hρ (t : I) : ContDiff ℝ 1 (ρ t) :=
    (contDiff_cirGaussianCompensatedCorrelationPath ha.le hb ν ξ (ν/rate) t).of_le (by norm_num)
  have hDb (t : I) (x : ℝ) : |D t x|+|deriv (D t) x| ≤ D₀*a := (hInputs ha ha₁ t x j).1
  have hρb (t : I) (x : ℝ) : |ρ t x| ≤ 1/2 := (hInputs ha ha₁ t x j).2.1
  have hρd (t : I) (x : ℝ) : |ρ t x|+|deriv (ρ t) x| ≤ R₀ := (hInputs ha ha₁ t x j).2.2.1
  have hLb (t : I) (x : ℝ) : |ℓ t x| ≤ b+1 := (hInputs ha ha₁ t x j).2.2.2.1
  have hqb (t : I) (x : ℝ) : |q t x| ≤ Q₀ := (hInputs ha ha₁ t x j).2.2.2.2
  constructor
  · have h := cirStationaryPhysicalPriceCenteredGarding hν hr j hT ha haB hξ hR hR₁ hD₀ hR₀ hL₀
      hQ₀ D ρ ℓ q hD hρ hDb hρb hρd hLb hqb (ha₁.trans (hCap true))
    exact ⟨_,_,h.1,h.2.1,h.2.2⟩
  · intro heavy
    have h := cirStationaryPhysicalPriceLocalGarding hν hr j hT heavy ha haB hξ hR hR₁ hD₀ hR₀ hL₀
      hQ₀ D ρ ℓ q hD hρ hDb hρb hρd hLb hqb (ha₁.trans (hCap false))
    exact ⟨_,_,h.1,h.2.1,h.2.2⟩

end DufetelleMath.MathematicalFinance
