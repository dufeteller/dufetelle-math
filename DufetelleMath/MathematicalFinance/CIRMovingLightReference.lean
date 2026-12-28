/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGeneratorForward
import DufetelleMath.MathematicalFinance.CIRFreezeReference
import DufetelleMath.MathematicalFinance.CIRPhysicalJetEquation

/-! Matching the light equation with both derivatives of the moving ratio. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "G" => cirPhysicalJetTimeGraph ν rate j T false
local notation "F" => cirPhysicalJetSource ν rate j T false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "R[" l "]" => cirPhysicalFluxPairSource hν hr j false l 0
local notation "Loc" => cirLocalSpatialForm hν hr ξ j false
local notation "Full" => cirFullLinearizedSpatialForm hν hr j ξ
local notation "BC" => BoundedContinuousFunction ℝ ℝ
local notation "P[" g "]" => cirPriceCoefficientLiftWeight hν hr j false (cirBoundedPriceCoefficient j g)

/-- Preserve the matching of the test score and the reaction with the
price and time derivatives of the reference density ratio. -/
def HasCIRMovingLightReferenceAt (a₀ : ℝ) (q c₀ : ℝ → ℝ) (F₀ D : ℝ → ℝ) (stationary : Bool)
    (u : V) (du : V →L[ℝ] ℝ) (f : H × H) : Prop :=
  ∃ a b c L r : B,
    (∀ᵐ z ∂μ, a z = a₀) ∧ (∀ᵐ z ∂μ, b z = a₀/2 * (1 + q z.1)) ∧
    (∀ᵐ z ∂μ, c z = c₀ z.1) ∧ (∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1) ∧
    (if stationary then r = 0 else ∀ U : V, (∀ᵐ z ∂μ, S[0] U z = 1) →
      S[1] U = 0 → S[2] U = 0 → Loc a b c L 0 r U = 0) ∧
    (∀ᵐ z ∂μ, deriv F₀ z.1 = -L z * F₀ z.1) ∧ (∀ᵐ z ∂μ, D z.1 = r z * F₀ z.1) ∧
    du + Full a b c L r u = R[L] f

theorem hasCIRMovingLightReferenceAt_of_profiles (a₀ : ℝ) (q c₀ : ℝ → ℝ) (F₀ D : ℝ → ℝ) (stationary : Bool)
    (u : V) (du : V →L[ℝ] ℝ) (f : H × H) (a b c L r : BC)
    (hx : ∀ x, deriv F₀ x = -L x * F₀ x) (hd : ∀ x, D x = r x * F₀ x)
    (ha : ∀ x, a x = a₀) (hb : ∀ x, b x = a₀/2*(1+q x))
    (hc : ∀ x, c x = c₀ x) (hL : ∀ x, L x = cirPriceBandScore j x - q x)
    (hr' : if stationary then P[r] = 0 else ∀ U : V, (∀ᵐ z ∂μ, S[0] U z = 1) →
      S[1] U = 0 → S[2] U = 0 → Loc P[a] P[b] P[c] P[L] 0 P[r] U = 0)
    (he : du + Full P[a] P[b] P[c] P[L] P[r] u = R[P[L]] f) :
    HasCIRMovingLightReferenceAt hν hr ξ j a₀ q c₀ F₀ D stationary u du f := by
  let lift := cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr false
  refine ⟨P[a],P[b],P[c],P[L],P[r],?_,?_,?_,?_,hr',?_,?_,he⟩
  · exact (lift a).mono fun z hz => hz.trans (ha z.1)
  · exact (lift b).mono fun z hz => hz.trans (hb z.1)
  · exact (lift c).mono fun z hz => hz.trans (hc z.1)
  · exact (lift L).mono fun z hz => hz.trans (hL z.1)

  · exact (lift L).mono fun z hz => (hx z.1).trans (congrArg (fun v => -v * F₀ z.1) hz.symm)
  · exact (lift r).mono fun z hz => (hd z.1).trans (congrArg (fun v => v * F₀ z.1) hz.symm)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

/-- The same ratio and time derivative work for every flux and every
order-zero light solution on the chosen band. -/
def HasCIRMovingLightReference (a₀ : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)
    (stationary : Bool) (p : ℝ → ℝ → ℝ) (P : CIRPhysicalJetEquation ν rate j T) : Prop :=
  ∃ f d : ℝ → ℝ → ℝ, IsCIRMovingRatio T f d ∧
    (∀ t ∈ Icc 0 T, ∀ x, f t x = p t x / cirPriceBandWeight j x) ∧
    ∀ (g : G) (y : F), P.light g = P.raw y → ∀ᵐ t ∂τ,
      HasCIRMovingLightReferenceAt hν hr ξ j a₀ (q 0 t) (c 0 t) (f t) (d t)
        stationary (g.val.1 t) (g.val.2 t) (y t)

end DufetelleMath.MathematicalFinance
