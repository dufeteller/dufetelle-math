/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryBoundedPricePath
import DufetelleMath.MathematicalFinance.CIRStationaryCommonGarding

/-! From smooth physical price paths to the centered and local stationary Gårding forms. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace DufetelleMath.MathematicalFinance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (hT : 0 ≤ T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "A" => BoundedContinuousFunction ℝ ℝ
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "P[" b "]" => cirPriceCoefficientLiftWeight hν hr j b
local notation "S[" b "]" => cirClosedEnergyGraph_component ν rate μ[b] 0

/-- The covariance lift at stationary physical variance transports the smooth
correlation by the exact constant normalization of the CIR pivot. -/
noncomputable def cirBoundedStationaryCovariancePath (a ξ : ℝ) (ρ : C(Θ,A)) : C(Θ,A) :=
  (Real.sqrt a*ξ*Real.sqrt (rate/ν)) • ρ

private theorem cirBoundedStationaryCovariancePath_apply (a ξ : ℝ) (ρ : C(Θ,A)) (t : Θ) (x : ℝ) :
    cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ t x =
      ρ t x*Real.sqrt a*ξ*Real.sqrt (rate/ν) := by
  change (Real.sqrt a*ξ*Real.sqrt (rate/ν))*ρ t x = _
  ring

include hT in
/-- The bounded continuous physical inputs satisfy the actual local form
at either weight, with the constants of the stationary Gårding estimate. -/
theorem cirStationaryPhysicalPriceLocalGarding (heavy : Bool) [IsLocallyFiniteMeasure μ[heavy]]
    {a ξ r D₀ R₀ L₀ Q₀ : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hξ : 0 < ξ)
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (hD₀ : 0 ≤ D₀) (hR₀ : 0 ≤ R₀) (hL₀ : 0 ≤ L₀) (hQ₀ : 0 ≤ Q₀)
    (D ρ L q : C(Θ,A)) (hD : ∀ t, ContDiff ℝ 1 (D t)) (hρ : ∀ t, ContDiff ℝ 1 (ρ t))
    (hDb : ∀ t x, |D t x|+|deriv (D t) x| ≤ D₀*a)
    (hρb : ∀ t x, |ρ t x| ≤ r) (hρd : ∀ t x, |ρ t x|+|deriv (ρ t) x| ≤ R₀)
    (hLb : ∀ t x, |L t x| ≤ L₀) (hqb : ∀ t x, |q t x| ≤ Q₀) :
    let A₀ := cirBoundedPriceCoefficient j (BoundedContinuousFunction.const ℝ a)
    let d := cirBoundedPriceCoefficientPath j D
    let c := cirBoundedPriceCoefficientPath j (cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ)
    let ℓ := cirBoundedPriceCoefficientPath j L
    let q₀ := cirBoundedPriceCoefficientPath j q
    let x := (1-r)/2
    let y := (1-r)/2*ξ^2
    let C₀ := R₀*|ξ| * Real.sqrt (rate/ν)
    let H₀ := (D₀*rate/ν+C₀*rate)/2
    let H₁ := L₀^2*(rate/ν)/(4*(x/2))+r^2*ξ^2*L₀^2*(rate/ν)/(4*(y/4))
    let H₂ := L₀*((rate/ν)*D₀+rate*C₀)
    let M₁ := C₀*ν/2
    let M₃ := L₀*ν*C₀
    let M₄ := Q₀+ξ^4/(64*(y/4))
    let κ := min (a*(x/2)) ((y/2)/2)
    let β := M₁+M₃+M₄+(H₀+H₁+H₂)*(a+Real.sqrt a)*(2*(if heavy then ν+1 else ν)/rate)+κ
    a ≤ ((y/2)/(4*(4/rate^2)*(H₀+H₁+H₂+1)))^2 →
    0 < κ ∧ 0 ≤ β ∧ ∀ t (u : cirClosedEnergyGraph ν rate μ[heavy]),
      κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy (P[heavy] A₀) (P[heavy] (d t)) (P[heavy] (c t))
        (P[heavy] (ℓ t)) (cirStationaryVerticalTestScoreClass (rate := rate) hν j heavy) (P[heavy] (q₀ t)) u u +
          β*‖S[heavy] u‖^2 := by
  intro A₀ d c ℓ q₀ x y C₀ H₀ H₁ H₂ M₁ M₃ M₄ κ β hsmall
  have haEq : P[heavy] A₀ =ᵐ[μ[heavy]] fun _ => a :=
    cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr heavy _
  have hdEq (t : Θ) : P[heavy] (d t) =ᵐ[μ[heavy]] fun z => D t z.1 :=
    cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr heavy _
  have hcEq (t : Θ) : P[heavy] (c t) =ᵐ[μ[heavy]]
      fun z => ρ t z.1*Real.sqrt a*ξ*Real.sqrt (rate/ν) :=
    (cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr heavy
      ((cirBoundedStationaryCovariancePath (ν := ν) (rate := rate) a ξ ρ) t)).mono
      (fun z hz => hz.trans (cirBoundedStationaryCovariancePath_apply a ξ ρ t z.1))
  have hlEq (t : Θ) : P[heavy] (ℓ t) =ᵐ[μ[heavy]] fun z => L t z.1 :=
    cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr heavy _
  have hqEq (t : Θ) : ∀ᵐ z ∂μ[heavy], |P[heavy] (q₀ t) z| ≤ Q₀ :=
    (cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr heavy (q t)).mono
      (fun z hz => hz.symm ▸ hqb t z.1)
  exact cirStationaryLocalPhysical_commonGarding hν hr j hT heavy ha ha₁ hξ hr₀ hr₁ hD₀ hR₀ hL₀ hQ₀
    (fun t => D t) (fun t => ρ t) (fun t => L t) hD hρ (fun t => (L t).continuous) hDb hρb hρd hLb
    (P[heavy] A₀) (cirStationaryVerticalTestScoreClass (rate := rate) hν j heavy)
    (fun t => P[heavy] (d t)) (fun t => P[heavy] (c t)) (fun t => P[heavy] (ℓ t)) (fun t => P[heavy] (q₀ t))
    haEq hdEq hcEq hlEq (cirStationaryVerticalTestScoreClass_ae (rate := rate) hν j heavy) hqEq hsmall

end DufetelleMath.MathematicalFinance
