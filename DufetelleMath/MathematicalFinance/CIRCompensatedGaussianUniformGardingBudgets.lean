/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianGarding

/-! Center- and horizon-independent Gårding constants of the compensated physical reference. -/

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2700000

namespace DufetelleMath.MathematicalFinance

/-- The order-zero coercivity constant of a stationary physical form. -/
noncomputable def cirUniformPhysicalGardingCoercivity (ν ξ r a : ℝ) (centered : Bool) : ℝ :=
  let x := if centered then (1-r)/2*((ν-1)/ν) else (1-r)/2
  let y := (1-r)/2*ξ^2
  min (a*(x/2)) ((y/2)/2)

/-- The order-zero shift of the stationary form depends on its physical bounds and weight. -/
noncomputable def cirUniformPhysicalGardingShift (ν rate ξ r a D₀ R₀ L₀ Q₀ : ℝ)
    (centered heavy : Bool) : ℝ :=
  let x := if centered then (1-r)/2*((ν-1)/ν) else (1-r)/2
  let y := (1-r)/2*ξ^2
  let C₀ := R₀ * |ξ| * Real.sqrt (rate/ν)
  let H₀ := (D₀*rate/ν+C₀*rate)/2
  let H₁ := if centered then L₀^2*(rate/ν)/(4*(x/4))+r^2*ξ^2*L₀^2*(rate/ν)/(4*(y/2))
    else L₀^2*(rate/ν)/(4*(x/2))+r^2*ξ^2*L₀^2*(rate/ν)/(4*(y/4))
  let H₂ := L₀*((rate/ν)*D₀+rate*C₀)
  let κ := cirUniformPhysicalGardingCoercivity ν ξ r a centered
  let M₁ := C₀*ν/2
  let M₃ := L₀*ν*C₀
  if centered then
    let M₀ := C₀*ν/2*(1+1/ν)
    let M₂ := ((ν/2)*C₀*(Real.sqrt (ν/(ν-1))+1)+D₀)^2*(1+1/ν)/x
    let M₄ := L₀*(D₀+(ν/2)*C₀)*(1+1/ν)+Q₀
    M₀+M₁+M₂+M₃+M₄+(H₀+H₁+H₂)*(a+Real.sqrt a)*(2*ν/rate)+κ
  else
    let M₄ := Q₀+ξ^4/(64*(y/4))
    M₁+M₃+M₄+(H₀+H₁+H₂)*(a+Real.sqrt a)*(2*(if heavy then ν+1 else ν)/rate)+κ

/-- The coercivity and Gårding shifts of the compensated reference can be fixed before choosing
any price center or time horizon. -/
theorem exists_cirCompensatedGaussianUniformGardingBudgets {b ν rate ξ : ℝ}
    (hb : 1 ≤ b) (hν : 1 < ν) (hr : 0 < rate) (hξ : 0 < ξ) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ {a : ℝ} (ha : 0 < a), a ≤ a₀ →
      ∃ (κ : Bool → ℝ) (β : Bool → Bool → ℝ),
        (∀ centered, 0 < κ centered) ∧ (∀ centered heavy, 0 ≤ β centered heavy) ∧
          ∀ {T : ℝ} (j : ℝ) (_hT : 0 ≤ T)
            [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
            [∀ heavy : Bool, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)],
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
            (∀ t (u : cirClosedEnergyGraph ν rate (μ false)), cirClosedEnergyMarginal hν hr j false u = 0 →
              κ true*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false (W A₀) (W (d t)) (W (c t)) (W (L t)) 0 (W (Q t)) u u +
                β true false*‖cirClosedEnergyGraph_component ν rate (μ false) 0 u‖^2) ∧
            ∀ heavy : Bool, ∀ t (u : cirClosedEnergyGraph ν rate (μ heavy)),
              κ false*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy (P heavy A₀) (P heavy (d t)) (P heavy (c t))
                (P heavy (L t)) (cirStationaryVerticalTestScoreClass (rate := rate) hν j heavy) (P heavy (Q t)) u u +
                β false heavy*‖cirClosedEnergyGraph_component ν rate (μ heavy) 0 u‖^2 := by
  obtain ⟨a₀,D₀,R₀,Q₀,ha₀,ha₀₁,hD₀,hR₀,hQ₀,hCap,hInputs⟩ :=
    exists_cirCompensatedGaussianGardingInputs hb hν hξ hr
  refine ⟨a₀,ha₀,?_⟩
  intro a ha ha₁
  let r : ℝ := 1/2
  let κ := cirUniformPhysicalGardingCoercivity ν ξ r a
  let β := cirUniformPhysicalGardingShift ν rate ξ r a D₀ R₀ (b+1) Q₀
  have hν₀ := zero_lt_one.trans hν
  have hν₁ := sub_pos.mpr hν
  have hL₀ : 0 ≤ b+1 := by have := zero_le_one.trans hb; positivity
  have hR : 0 ≤ r := by norm_num [r]
  have hR₁ : r < 1 := by norm_num [r]
  have hR₂ : 0 < 1-r := sub_pos.mpr hR₁
  have hκ (centered : Bool) : 0 < κ centered := by
    cases centered <;> simp only [κ,cirUniformPhysicalGardingCoercivity,Bool.false_eq_true,ite_false,ite_true] <;> positivity
  have hβ (centered heavy : Bool) : 0 ≤ β centered heavy := by
    cases centered <;> cases heavy <;>
      simp only [β,cirUniformPhysicalGardingShift,Bool.false_eq_true,ite_false,ite_true] <;>
      have hc : 0 ≤ cirUniformPhysicalGardingCoercivity ν ξ r a false := (hκ false).le <;>
      have hct : 0 ≤ cirUniformPhysicalGardingCoercivity ν ξ r a true := (hκ true).le <;> positivity
  refine ⟨κ,β,hκ,hβ,?_⟩
  intro T j hT _ _ D ρ ℓ q A₀ d c L Q μ P W
  let I := Icc (0 : ℝ) T
  have haB : a ≤ 1 := ha₁.trans ha₀₁
  have hD (t : I) : ContDiff ℝ 1 (D t) :=
    (contDiff_cirGaussianCompensatedDriftPath ha.le hb t).of_le (by norm_num)
  have hρ (t : I) : ContDiff ℝ 1 (ρ t) :=
    (contDiff_cirGaussianCompensatedCorrelationPath ha.le hb ν ξ (ν/rate) t).of_le (by norm_num)
  have hDb (t : I) (x : ℝ) : |D t x|+|deriv (D t) x| ≤ D₀*a := (hInputs ha ha₁ t x j).1
  have hρb (t : I) (x : ℝ) : |ρ t x| ≤ r := (hInputs ha ha₁ t x j).2.1
  have hρd (t : I) (x : ℝ) : |ρ t x|+|deriv (ρ t) x| ≤ R₀ := (hInputs ha ha₁ t x j).2.2.1
  have hLb (t : I) (x : ℝ) : |ℓ t x| ≤ b+1 := (hInputs ha ha₁ t x j).2.2.2.1
  have hqb (t : I) (x : ℝ) : |q t x| ≤ Q₀ := (hInputs ha ha₁ t x j).2.2.2.2
  constructor
  · have h := cirStationaryPhysicalPriceCenteredGarding hν hr j hT ha haB hξ hR hR₁ hD₀ hR₀ hL₀
      hQ₀ D ρ ℓ q hD hρ hDb hρb hρd hLb hqb (ha₁.trans (hCap true))
    exact h.2.2
  · intro heavy
    have h := cirStationaryPhysicalPriceLocalGarding hν hr j hT heavy ha haB hξ hR hR₁ hD₀ hR₀ hL₀
      hQ₀ D ρ ℓ q hD hρ hDb hρb hρd hLb hqb (ha₁.trans (hCap false))
    exact h.2.2

end DufetelleMath.MathematicalFinance
