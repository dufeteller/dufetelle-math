/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryPricePathGarding

/-! Centered Gårding estimate for bounded continuous physical price paths. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace DufetelleMath.MathematicalFinance

/-- The historical light lift has the centered physical Gårding constants
when the common bounded continuous paths satisfy the differentiability budgets. -/
theorem cirStationaryPhysicalPriceCenteredGarding {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (hT : 0 ≤ T)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    {a ξ r D₀ R₀ L₀ Q₀ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hξ : 0 < ξ)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hD₀ : 0 ≤ D₀) (hR₀ : 0 ≤ R₀) (hL₀ : 0 ≤ L₀) (hQ₀ : 0 ≤ Q₀)
    (D ρ L q : C(Icc (0 : ℝ) T, BoundedContinuousFunction ℝ ℝ))
    (hD : ∀ t, ContDiff ℝ 1 (D t)) (hρ : ∀ t, ContDiff ℝ 1 (ρ t))
    (hDb : ∀ t x, |D t x|+|deriv (D t) x| ≤ D₀*a)
    (hρb : ∀ t x, |ρ t x| ≤ r) (hρd : ∀ t x, |ρ t x|+|deriv (ρ t) x| ≤ R₀)
    (hLb : ∀ t x, |L t x| ≤ L₀) (hqb : ∀ t x, |q t x| ≤ Q₀) :
    let A₀ := cirBoundedPriceCoefficient j (BoundedContinuousFunction.const ℝ a)
    let d := cirBoundedPriceCoefficientPath j D
    let c := cirBoundedPriceCoefficientPath j (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
    let ℓ := cirBoundedPriceCoefficientPath j L
    let q₀ := cirBoundedPriceCoefficientPath j q
    let P := cirLightPriceCoefficientLift hν hr j
    let μ := cirEnergyMeasure ν rate j false
    let x := (1-r)/2*((ν-1)/ν)
    let y := (1-r)/2*ξ^2
    let C₀ := R₀*|ξ| * Real.sqrt (rate/ν)
    let H₀ := (D₀*rate/ν+C₀*rate)/2
    let H₁ := L₀^2*(rate/ν)/(4*(x/4))+r^2*ξ^2*L₀^2*(rate/ν)/(4*(y/2))
    let H₂ := L₀*((rate/ν)*D₀+rate*C₀)
    let M₀ := C₀*ν/2*(1+1/ν)
    let M₁ := C₀*ν/2
    let M₂ := ((ν/2)*C₀*(Real.sqrt (ν/(ν-1))+1)+D₀)^2*(1+1/ν)/x
    let M₃ := L₀*ν*C₀
    let M₄ := L₀*(D₀+(ν/2)*C₀)*(1+1/ν)+Q₀
    let κ := min (a*(x/2)) ((y/2)/2)
    let β := M₀+M₁+M₂+M₃+M₄+(H₀+H₁+H₂)*(a+Real.sqrt a)*(2*ν/rate)+κ
    a ≤ ((y/2)/(4*(4/rate^2)*(H₀+H₁+H₂+1)))^2 →
    0 < κ ∧ 0 ≤ β ∧ ∀ t (u : cirClosedEnergyGraph ν rate μ), cirClosedEnergyMarginal hν hr j false u = 0 →
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j false (P A₀) (P (d t)) (P (c t)) (P (ℓ t)) 0 (P (q₀ t)) u u +
        β*‖cirClosedEnergyGraph_component ν rate μ 0 u‖^2 := by
  intro A₀ d c ℓ q₀ P μ x y C₀ H₀ H₁ H₂ M₀ M₁ M₂ M₃ M₄ κ β hsmall
  have hLift (b : BoundedContinuousFunction ℝ ℝ) :
      P (cirBoundedPriceCoefficient j b) =ᵐ[μ] fun z => b z.1 := by
    rw [show P (cirBoundedPriceCoefficient j b) = cirPriceCoefficientLiftWeight hν hr j false (cirBoundedPriceCoefficient j b)
      from (cirPriceCoefficientLiftWeight_light hν hr j _).symm]
    exact cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr false b
  have hcEq (t : Icc (0 : ℝ) T) : P (c t) =ᵐ[μ] fun z => ρ t z.1*Real.sqrt a*ξ*Real.sqrt (rate/ν) := by
    refine (hLift (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ t)).mono (fun z hz => hz.trans ?_)
    change (Real.sqrt a*ξ*Real.sqrt (rate/ν))*ρ t z.1 = _
    ring
  exact cirStationaryLightPhysical_commonGarding hν hr j hT ha ha₁ hξ hr₀ hr₁ hD₀ hR₀ hL₀ hQ₀
    (fun t => D t) (fun t => ρ t) (fun t => L t) hD hρ (fun t => (L t).continuous) hDb hρb hρd hLb
    (P A₀) (fun t => P (d t)) (fun t => P (c t)) (fun t => P (ℓ t)) (fun t => P (q₀ t))
    (hLift _) (fun t => hLift (D t)) hcEq (fun t => hLift (L t))
    (fun t => (hLift (q t)).mono fun z hz => hz.symm ▸ hqb t z.1) hsmall

end DufetelleMath.MathematicalFinance
