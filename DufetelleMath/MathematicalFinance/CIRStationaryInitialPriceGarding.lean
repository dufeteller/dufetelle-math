/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceCoefficientPaths
import DufetelleMath.MathematicalFinance.CIRStationaryCommonVarianceCap

/-! Simultaneous stationary Gårding forms for the actual initial price profile. -/

open Set MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 3700000

namespace DufetelleMath.MathematicalFinance

/-- The normalized price of Theorem 19.1 with sufficiently small variance
supplies the centered light estimate and both local estimates on the actual
coefficient paths used by the stationary inverse. -/
theorem cirStationaryInitialPriceGarding {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (hT : 0 ≤ T)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    [∀ heavy : Bool, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {a b ξ r R₀ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hb : 1 ≤ b) (hξ : 0 < ξ)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hR₀ : 0 ≤ R₀)
    (ρ : C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ))
    (hρ : ∀ t, ContDiff ℝ 1 (ρ t)) (hρb : ∀ t x, |ρ t x| ≤ r)
    (hρd : ∀ t x, |ρ t x|+|deriv (ρ t) x| ≤ R₀)
    (hSmall : ∀ centered, a ≤ cirStationaryGardingVarianceCap ν rate ξ r (1/2+b) R₀ (b+1) centered) :
    let A₀ := cirBoundedPriceCoefficient j (BoundedContinuousFunction.const ℝ a)
    let d := cirBoundedPriceCoefficientPath j (cirStationaryBoundedPriceDriftPath (T := T) ha.le (zero_le_one.trans hb))
    let c := cirBoundedPriceCoefficientPath j (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
    let ℓ := cirBoundedPriceCoefficientPath j (cirStationaryOperatorPriceScorePath (T := T) (zero_le_one.trans hb) j)
    let μ (heavy : Bool) := cirEnergyMeasure ν rate j heavy
    let P (heavy : Bool) := cirPriceCoefficientLiftWeight hν hr j heavy
    let L := cirLightPriceCoefficientLift hν hr j
    (∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧ ∀ t (u : cirClosedEnergyGraph ν rate (μ false)),
      cirClosedEnergyMarginal hν hr j false u = 0 →
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false (L A₀) (L (d t)) (L (c t)) (L (ℓ t)) 0 0 u u +
        β*‖cirClosedEnergyGraph_component ν rate (μ false) 0 u‖^2) ∧
    ∀ heavy : Bool, ∃ κ β : ℝ, 0 < κ ∧ 0 ≤ β ∧ ∀ t (u : cirClosedEnergyGraph ν rate (μ heavy)),
      κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy (P heavy A₀) (P heavy (d t)) (P heavy (c t))
        (P heavy (ℓ t)) (cirStationaryVerticalTestScoreClass (rate := rate) hν j heavy) 0 u u +
        β*‖cirClosedEnergyGraph_component ν rate (μ heavy) 0 u‖^2 := by
  intro A₀ d c ℓ μ P L
  let I := Icc (0 : ℝ) T
  let A := BoundedContinuousFunction ℝ ℝ
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  let D := cirStationaryBoundedPriceDriftPath (T := T) ha.le hb₀
  let S := cirStationaryOperatorPriceScorePath (T := T) hb₀ j
  let q : C(I,A) := 0
  have hD (t : I) : ContDiff ℝ 1 (D t) := (contDiff_cirStationaryPriceDrift a b).of_le le_top
  have hDb (t : I) (x : ℝ) : |D t x|+|deriv (D t) x| ≤ (1/2+b)*a :=
    abs_cirStationaryPriceDrift_add_deriv_le ha.le hb₀ x
  have hS (t : I) (x : ℝ) : |S t x| ≤ b+1 := by
    change |-cirStationaryPriceTestScore b j x| ≤ b+1
    rw [abs_neg]
    exact abs_cirStationaryPriceTestScore_le hb₀ j x
  have hq (t : I) (x : ℝ) : |q t x| ≤ 0 := by
    change |(0 : ℝ)| ≤ 0
    simp
  have hq0 (t : I) : cirBoundedPriceCoefficientPath j q t = 0 := (cirBoundedPriceCoefficient j).map_zero
  have hD₀ : 0 ≤ 1/2+b := by positivity
  have hL₀ : 0 ≤ b+1 := by positivity
  constructor
  · have h := cirStationaryPhysicalPriceCenteredGarding hν hr j hT ha ha₁ hξ hr₀ hr₁ hD₀ hR₀ hL₀
      le_rfl D ρ S q hD hρ hDb hρb hρd hS hq (hSmall true)
    refine ⟨_,_,h.1,h.2.1,fun t u hu => ?_⟩
    have he := h.2.2 t u hu
    rw [hq0 t,(cirLightPriceCoefficientLift hν hr j).map_zero] at he
    exact he
  · intro heavy
    have h := cirStationaryPhysicalPriceLocalGarding hν hr j hT heavy ha ha₁ hξ hr₀ hr₁ hD₀ hR₀ hL₀
      le_rfl D ρ S q hD hρ hDb hρb hρd hS hq (hSmall false)
    refine ⟨_,_,h.1,h.2.1,fun t u => ?_⟩
    have he := h.2.2 t u
    rw [hq0 t,(cirPriceCoefficientLiftWeight hν hr j heavy).map_zero] at he
    exact he

end DufetelleMath.MathematicalFinance
