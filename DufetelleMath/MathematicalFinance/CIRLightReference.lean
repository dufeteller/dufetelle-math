/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenPivotCriterion
import DufetelleMath.MathematicalFinance.CIRLocalBaseGarding
import DufetelleMath.MathematicalFinance.CIRPhysicalJetEquation

/-! A common description of the two reference forms in the light graph. -/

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

/-- The reference equation and its energy inequality use exactly the same
coefficient classes. At the compensated reference the unit solves the local form. -/
def HasCIRLightReferenceAt (a₀ : ℝ) (q c₀ : ℝ → ℝ) (κ β : ℝ) (stationary : Bool)
    (u : V) (du : V →L[ℝ] ℝ) (f : H × H) : Prop :=
  ∃ a b c L r : B,
    (∀ᵐ z ∂μ, a z = a₀) ∧ (∀ᵐ z ∂μ, b z = a₀/2 * (1 + q z.1)) ∧
    (∀ᵐ z ∂μ, c z = c₀ z.1) ∧ (∀ᵐ z ∂μ, L z = cirPriceBandScore j z.1 - q z.1) ∧
    (if stationary then r = 0 else ∀ U : V, (∀ᵐ z ∂μ, S[0] U z = 1) →
      S[1] U = 0 → S[2] U = 0 → Loc a b c L 0 r U = 0) ∧
    du + Full a b c L r u = R[L] f ∧
    ∀ v : V, κ*‖v‖^2 ≤ Loc a b c L 0 r v v + β*‖S[0] v‖^2

theorem hasCIRLightReferenceAt_of_profiles (a₀ : ℝ) (q c₀ : ℝ → ℝ) (κ β : ℝ) (stationary : Bool)
    (u : V) (du : V →L[ℝ] ℝ) (f : H × H) (a b c L r : BC)
    (hG : HasCIRLocalBaseGarding hν hr ξ j a b c L r κ β)
    (ha : ∀ x, a x = a₀) (hb : ∀ x, b x = a₀/2*(1+q x))
    (hc : ∀ x, c x = c₀ x) (hL : ∀ x, L x = cirPriceBandScore j x - q x)
    (hr' : if stationary then P[r] = 0 else ∀ U : V, (∀ᵐ z ∂μ, S[0] U z = 1) →
      S[1] U = 0 → S[2] U = 0 → Loc P[a] P[b] P[c] P[L] 0 P[r] U = 0)
    (he : du + Full P[a] P[b] P[c] P[L] P[r] u = R[P[L]] f) :
    HasCIRLightReferenceAt hν hr ξ j a₀ q c₀ κ β stationary u du f := by
  let lift := cirPriceCoefficientLiftWeight_boundedPriceCoefficient_ae j hν hr false
  refine ⟨P[a],P[b],P[c],P[L],P[r],?_,?_,?_,?_,hr',he,hG⟩
  · exact (lift a).mono fun z hz => hz.trans (ha z.1)
  · exact (lift b).mono fun z hz => hz.trans (hb z.1)
  · exact (lift c).mono fun z hz => hz.trans (hc z.1)
  · exact (lift L).mono fun z hz => hz.trans (hL z.1)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

/-- All solutions of the order-zero light equation have reference
coefficient classes at almost every date. -/
def HasCIRLightReference (a₀ : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) (κ β : ℝ)
    (stationary : Bool) (P : CIRPhysicalJetEquation ν rate j T) : Prop :=
  ∀ (g : G) (f : F), P.light g = P.raw f → ∀ᵐ t ∂τ,
    HasCIRLightReferenceAt hν hr ξ j a₀ (q 0 t) (c 0 t) κ β stationary (g.val.1 t) (g.val.2 t) (f t)

end DufetelleMath.MathematicalFinance
