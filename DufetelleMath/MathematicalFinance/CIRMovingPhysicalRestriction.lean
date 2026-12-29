/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankRestriction
import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRankLoad

/-! Division of the heavy test for the rank load on a physical field.
Here the input moments always use the original gamma law. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "H[" b "]" => (Lp ℝ 2 (μ[b]) : Type)
local notation "S[" b "]" => cirClosedEnergyGraph_component ν rate (μ[b]) 0
local notation "X[" b "]" => cirClosedEnergyGraph_component ν rate (μ[b]) 1
local notation "Y[" b "]" => cirClosedEnergyGraph_component ν rate (μ[b]) 2
local notation "M[" b "]" => cirClosedEnergyGraph_hardyMul hν hr j b false
local notation "test[" b "]" => cirInteriorTestOnGraph ν rate (μ[b])
local notation "T₀[" v "]" => test[false] v
local notation "T₁[" v "]" => test[true] (cirHeavyDividedInteriorTest v)
variable (s : CIRMovingSurfaceAt a₀ a₁ r) (d : CIRMovingDriftAt B) (α : ℝ)
  (hb : α ≤ rate/4)

local notation "V₀" => (cirClosedEnergyGraph ν rate (μ[false]) : Type)
local notation "ac" => cirMovingWeight_ac hν hr j
local notation "L[" b "]" => cirMovingRankSection hν hr j b α (by linarith)
local notation "Q" => cirMovingRankObservation hν hr j false 0 le_rfl
local notation "R[" b "]" => cirMovingStateRankLift hν hr j b d α hb
local notation "P" => cirMovingStateMoment hν hr j false 0 le_rfl
local notation "F[" b "]" => cirMovingPhysicalRank hν hr j b s d α hb

omit [IsLocallyFiniteMeasure (μ[true])] in
theorem cirMovingPhysicalRank_restrict (u : V₀) :
    F[false] u =ᵐ[μ[false]] F[true] u := by
  let f := Q (X[false] u)
  let g := P (S[false] u)
  let a (b : Bool) := s.halfMap (μ[b]) (L[b] f)
  have hc : α < rate := by linarith
  filter_upwards [Lp.coeFn_add (a false) (R[false] g),
    (ac).ae_le (Lp.coeFn_add (a true) (R[true] g)),
    s.halfMap_ae (μ[false]) (L[false] f),(ac).ae_le (s.halfMap_ae (μ[true]) (L[true] f)),
    cirMovingRankSection_ae hν hr j false α hc f,
    (ac).ae_le (cirMovingRankSection_ae hν hr j true α hc f),
    cirMovingStateRankLift_ae hν hr j false d α hb g,
    (ac).ae_le (cirMovingStateRankLift_ae hν hr j true d α hb g)]
      with z h₀ h₁ a₀' a₁' e₀ e₁ p₀ p₁
  change a false z = _ at a₀'
  change a true z = _ at a₁'
  change (a false + R[false] g : H[false]) z = (a true + R[true] g : H[true]) z
  rw [h₀,h₁,Pi.add_apply,Pi.add_apply,a₀',a₁',e₀,e₁,p₀,p₁]

theorem cirMovingPhysicalRankLoad_dividedTest (u : V₀) (v : cirInteriorTests) :
    cirMovingPhysicalRankLoad hν hr j false s d α hb u (T₀[v]) =
      cirMovingPhysicalRankLoad hν hr j true s d α hb u (T₁[v]) := by
  rw [cirMovingPhysicalRankLoad_apply,cirMovingPhysicalRankLoad_apply]
  exact cirMovingWeight_inner hν hr j _ _ _ _
    (cirMovingPhysicalRank_restrict hν hr j s d α hb u)
    (cirMovingDividedTest_horizontal hν hr j d v)

end DufetelleMath.MathematicalFinance
