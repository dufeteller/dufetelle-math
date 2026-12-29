/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFluxCompatibility
import DufetelleMath.MathematicalFinance.CIRPairedOrbitResolution

/-! The unpenalized light diagonal has precisely the feedback sign required by the two-weight resolution. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B ξ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "Θ" => Icc (0:ℝ) T
local notation "μ[" b "]" => cirEnergyMeasure ν rate (j:ℝ) b
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate (μ[b]) : Type)
local notation "X[" b "]" => (Lp (V[b]) 2 τ)
local notation "Y[" b "]" => (Lp ((V[b]) →L[ℝ] ℝ) 2 τ)
local notation "J[" b "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate (μ[b]) 0)
local notation "G[" b "]" => zeroTraceTimeGraph (μ := τ) (J[b]) 0
local notation "test[" b "]" => cirInteriorTestOnGraph ν rate (μ[b])
local notation "T₀[" v "]" => test[false] v
local notation "T₁[" v "]" => test[true] (cirHeavyDividedInteriorTest v)
local notation "Q" => cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top
  (cirMovingWeight_le hν hr (j:ℝ))
local notation "A" => cirMovingLightLocalPath hν hr j s d (ξ := ξ)
local notation "H[" b "]" => (Lp ℝ 2 (μ[b]) : Type)
local notation "U[" b "]" => (Lp ((H[b]) × (H[b])) 2 τ)
local notation "π₀" => projIcc 0 T hT
local notation "D[" b "]" => cirMovingFluxPath (a₀ := a₀) (a₁ := a₁) (r := r) (ξ := ξ) hν hr j b d
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "S" => cirBochnerFluxData_restrictHeavy (T := T) hν hr (j:ℝ)
local notation "J₀" => cirMovingLightDiagonal hν hr j s d hT'
local notation "A₁" => cirMovingHeavyForm hν hr j s d hT'
local notation "F₀" => cirMovingFullLightRank hν hr j s d hT'
local notation "F₁" => cirMovingFullRankPath hν hr j s d hT' true
local notation "M" => cirPhysicalJetMatches (T := T) hν hr (j:ℝ)
local notation "K₀" => cirMovingFullLightBudget hν hr a₀ a₁ r B ξ
local notation "K₁" => cirMovingHeavyInverseBudget hν hr a₀ a₁ r B ξ

private theorem balance {E : Type*} [AddCommGroup E] (f y a r : E) :
    f = y + (a-r) ↔ f+r = y+a := by rw [← add_sub_assoc,eq_sub_iff_add_eq]

def CIRMovingLightDiagonalIff : Prop :=
  ∀ (f : Y[false]) (u : G[false]),
    (f =ᵐ[τ] fun t => u.val.2 t + J₀ (π₀ t) (u.val.1 t)) ↔
      IsCIRMovingFullLightSolution hν hr j s d hT hT' f u

omit [IsLocallyFiniteMeasure (μ[true])] in
theorem cirMovingLightDiagonal_iff : CIRMovingLightDiagonalIff hν hr j s d hT hT' := by
  intro f u
  apply Filter.eventually_congr
  exact ae_of_all _ fun t => balance (f t) (u.val.2 t) (A (π₀ t) (u.val.1 t)) (F₀ (π₀ t) (u.val.1 t))

def CIRMovingPairedAgreement : Prop :=
  CompatibleOrbitPair hT (J[false]) (J[true]) J₀ A₁ (D[false]) (D[true]) F₁ S M

theorem cirMovingPairedAgreement (hξ : 0 < ξ) (h : HasCIRMovingPricePath s d) :
    CIRMovingPairedAgreement hν hr j s d hT hT' := by
  intro f y z u v hy hz hu hv
  have he := cirMovingFluxCompatibility hν hr j d hT (a₀ := a₀) (a₁ := a₁)
    (r := r) (ξ := ξ) f y z hy hz
  have hg := (cirMovingLightDiagonal_iff hν hr j s d hT hT' y u).mp hu
  have hm := cirMovingFullWeightAgreement hν hr j s d hT hT' hξ h y z u v he hg hv
  exact Eq.symm hm

end DufetelleMath.MathematicalFinance
