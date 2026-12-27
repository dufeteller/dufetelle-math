/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianUniformGardingBudgets
import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceGarding

/-! Uniform Gårding constants at the stationary initial-price reference. -/

open Set MeasureTheory
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace DufetelleMath.MathematicalFinance

/-- The coercivity and Gårding shifts of the stationary initial-price reference can be fixed before choosing
any price center or time horizon. -/
theorem exists_cirStationaryInitialPriceUniformGardingBudgets {b ν rate ξ r R₀ : ℝ}
    (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hR₀ : 0 ≤ R₀) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ →
      ∃ (κ : Bool → ℝ) (β : Bool → Bool → ℝ),
        (∀ centered, 0 < κ centered) ∧ (∀ centered heavy, 0 ≤ β centered heavy) ∧
          ∀ {T : ℝ} (j : ℝ) (_hT : 0 ≤ T)
            [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
            [∀ heavy : Bool, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
            (ρ : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ))
            (_hρ : ∀ t, ContDiff ℝ 1 (ρ t)) (_hρb : ∀ t x, |ρ t x| ≤ r)
            (_hρd : ∀ t x, |ρ t x|+|deriv (ρ t) x| ≤ R₀),
            let D := cirStationaryBoundedPriceDriftPath (T := T) ha.le (zero_le_one.trans hb)
            let ℓ := cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) j
            let q : C(Icc (0 : ℝ) T,BoundedContinuousFunction ℝ ℝ) := 0
            let A₀ := cirBoundedPriceCoefficient j (BoundedContinuousFunction.const ℝ a)
            let d := cirBoundedPriceCoefficientPath j D
            let c := cirBoundedPriceCoefficientPath j (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
            let L := cirBoundedPriceCoefficientPath j ℓ
            let Q := cirBoundedPriceCoefficientPath j q
            let μ (heavy : Bool) := cirEnergyMeasure ν rate j heavy
            let P (heavy : Bool) := cirPriceCoefficientLiftWeight hν hr j heavy
            let W := cirLightPriceCoefficientLift hν hr j
            (∀ t (u : cirClosedEnergyGraph ν rate (μ false)), cirClosedEnergyMarginal hν hr j false u = 0 →
              κ true*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false (W A₀) (W (d t)) (W (c t)) (W (L t)) 0 (W (Q t)) u u +
                β true false*‖cirClosedEnergyGraph_component ν rate (μ false) 0 u‖^2) ∧
            ∀ heavy : Bool, ∀ t (u : cirClosedEnergyGraph ν rate (μ heavy)),
              κ false*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy (P heavy A₀) (P heavy (d t)) (P heavy (c t))
                (P heavy (L t)) (cirStationaryVerticalTestScoreClass (rate := rate) hν j heavy) (P heavy (Q t)) u u +
                β false heavy*‖cirClosedEnergyGraph_component ν rate (μ heavy) 0 u‖^2 := by
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  let D₀ := 1/2+b
  let L₀ := b+1
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  have hL₀ : 0 ≤ L₀ := by dsimp only [L₀]; positivity
  obtain ⟨a₀,ha₀,ha₀₁,hCap⟩ := exists_cirStationaryCommonVarianceCap hν hr hξ hr₁ hD₀ hR₀ hL₀
  refine ⟨a₀,ha₀,?_⟩
  intro a ha ha₁
  let κ := cirUniformPhysicalGardingCoercivity ν ξ r a
  let β := cirUniformPhysicalGardingShift ν rate ξ r a D₀ R₀ L₀ 0
  have hν₀ := zero_lt_one.trans hν
  have hν₁ := sub_pos.mpr hν
  have hR₂ : 0 < 1-r := sub_pos.mpr hr₁
  have hκ (centered : Bool) : 0 < κ centered := by
    cases centered <;> simp only [κ,cirUniformPhysicalGardingCoercivity,Bool.false_eq_true,ite_false,ite_true] <;> positivity
  have hβ (centered heavy : Bool) : 0 ≤ β centered heavy := by
    cases centered <;> cases heavy <;>
      simp only [β,cirUniformPhysicalGardingShift,Bool.false_eq_true,ite_false,ite_true] <;>
      have hc : 0 ≤ cirUniformPhysicalGardingCoercivity ν ξ r a false := (hκ false).le <;>
      have hct : 0 ≤ cirUniformPhysicalGardingCoercivity ν ξ r a true := (hκ true).le <;> positivity
  refine ⟨κ,β,hκ,hβ,?_⟩
  intro T j hT _ _ ρ hρ hρb hρd D ℓ q A₀ d c L Q μ P W
  let I := Icc (0 : ℝ) T
  have haB : a ≤ 1 := ha₁.trans ha₀₁
  have hD (t : I) : ContDiff ℝ 1 (D t) := (contDiff_cirStationaryPriceDrift a b).of_le le_top
  have hDb (t : I) (x : ℝ) : |D t x|+|deriv (D t) x| ≤ D₀*a :=
    abs_cirStationaryPriceDrift_add_deriv_le ha.le hb₀ x
  have hLb (t : I) (x : ℝ) : |ℓ t x| ≤ L₀ := by
    change |-cirStationaryPriceTestScore b j x| ≤ b+1
    rw [abs_neg]
    exact abs_cirStationaryPriceTestScore_le hb₀ j x
  have hqb (t : I) (x : ℝ) : |q t x| ≤ 0 := by
    change |(0 : ℝ)| ≤ 0
    simp
  constructor
  · have h := cirStationaryPhysicalPriceCenteredGarding hν hr j hT ha haB hξ hr₀ hr₁ hD₀ hR₀ hL₀
      le_rfl D ρ ℓ q hD hρ hDb hρb hρd hLb hqb (ha₁.trans (hCap true))
    exact h.2.2
  · intro heavy
    have h := cirStationaryPhysicalPriceLocalGarding hν hr j hT heavy ha haB hξ hr₀ hr₁ hD₀ hR₀ hL₀
      le_rfl D ρ ℓ q hD hρ hDb hρb hρd hLb hqb (ha₁.trans (hCap false))
    exact h.2.2

end DufetelleMath.MathematicalFinance
