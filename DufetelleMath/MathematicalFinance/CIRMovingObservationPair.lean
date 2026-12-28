/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingTiltCoordinates

/-! Composition and duality identities for the original gamma
observation on the moving graph. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

open DufetelleMath.Analysis
variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "W" => cirConstantMarginalGraph hν hr j heavy
local notation "T[" a "," h "]" => cirEnergyGraph_inverseTilt hν hr j heavy a h
local notation "Z[" a "," h "]" => cirMovingCenteredObservation hν hr j heavy a h

theorem cirEnergyGraph_inverseTilt_add (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) (u : V) :
    T[α,ha] (T[β,hb] u) = T[α+β,add_nonneg ha hb] u := by
  apply cirClosedEnergyGraph_state_injective hν hr j heavy
  rw [cirEnergyGraph_inverseTilt_state,cirEnergyGraph_inverseTilt_state,
    cirEnergyGraph_inverseTilt_state]
  apply Lp.ext
  let v := cirPivotInverseTilt hν (rate := rate) j heavy β hb (S u)
  filter_upwards [cirPivotInverseTilt_ae hν j heavy α ha v,
    cirPivotInverseTilt_ae hν j heavy β hb (S u),
    cirPivotInverseTilt_ae hν j heavy (α+β) (add_nonneg ha hb) (S u)] with z hA hB hC
  change v z = _ at hB
  rw [hA,hB,hC,← mul_assoc,← Real.exp_add,show -α/2*z.2+-β/2*z.2 = -(α+β)/2*z.2 by ring]

theorem cirMovingCenteredObservation_inverseTilt_section (α : ℝ) (ha : 0 ≤ α) (v : W) :
    Z[α,ha] (T[α,ha] v.val) = ((rate/(rate+α))^ν) • v := by
  change cirConstantMarginalProjection hν hr j heavy (T[α,ha] (T[α,ha] v.val)) = _
  rw [cirEnergyGraph_inverseTilt_add hν hr j heavy α α ha ha v.val]
  have h := cirMovingCenteredObservation_section hν hr j heavy (α+α) (add_nonneg ha ha) v
  rw [show (α+α)/2 = α by ring] at h
  exact h

section Light
variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "V₀" => (cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false) : Type)
local notation "S₀" => cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j false) 0
local notation "W₀" => cirConstantMarginalGraph hν hr j false
local notation "P" => cirClosedConstantMeanLift hν hr j false
local notation "J" => hilbertPivotMass S₀

theorem cirMovingCenteredObservation_pivot (α : ℝ) (ha : 0 ≤ α) (u : V₀) (v : W₀) :
    J u (cirEnergyGraph_inverseTilt hν hr j false α ha v.val) =
      J (cirMovingCenteredObservation hν hr j false α ha u).val v.val := by
  let w := cirEnergyGraph_inverseTilt hν hr j false α ha u
  have hm : cirClosedEnergyMarginal hν hr j false (w-P w) = 0 := by
    rw [map_sub,cirClosedConstantMeanLift_marginal,sub_self]
  have hz : J (w-P w) (P v.val) = 0 :=
    cirClosedConstantMeanLift_light_pivot_orthogonal hν hr j _ v.val hm
  rw [(mem_cirConstantMarginalGraph_iff hν hr j false _).mp v.property,
    map_sub,sub_apply,sub_eq_zero] at hz
  change _ = J (P w) v.val
  rw [← hz,hilbertPivotMass_apply,hilbertPivotMass_apply,
    cirEnergyGraph_inverseTilt_state hν hr j false α ha v.val,
    cirPivotInverseTilt_symmetric hν j false α ha,
    ← cirEnergyGraph_inverseTilt_state hν hr j false α ha u]
end Light

end DufetelleMath.MathematicalFinance
