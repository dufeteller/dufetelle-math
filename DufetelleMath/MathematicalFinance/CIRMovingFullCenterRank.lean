/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenterRank
import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRankLoad

/-! Transport of the physical rank load with the input observed
under the untilted gamma measure. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℤ)
  (b : Bool) [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) b)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" i "]" => cirEnergyMeasure ν rate (i:ℝ) b
local notation "H[" i "]" => (Lp ℝ 2 (μ[i]) : Type)
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate (μ[i]) : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate (μ[i]) 0
local notation "X[" i "]" => cirClosedEnergyGraph_component ν rate (μ[i]) 1
local notation "Y[" i "]" => cirClosedEnergyGraph_component ν rate (μ[i]) 2
local notation "M[" i "]" => cirClosedEnergyGraph_hardyMul hν hr (i:ℝ) b false
local notation "P" => cirClosedEnergyGraph_changeCenter ν₀ hr (j:ℝ) (k:ℝ) b
local notation "Q" => cirEnergyGraph_changeCenterTestAdjoint hν hr (j:ℝ) (k:ℝ) b
local notation "W" => cirPriceShiftWeight (j:ℝ) ((k:ℝ)-j)
local notation "ac" => Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr (k:ℝ) (j:ℝ) b)
local notation "co" => cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr (j:ℝ) (k:ℝ) b

variable [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) false)]
  (s : CIRMovingSurfaceAt a₀ a₁ r) {d e : CIRMovingDriftAt B} (α : ℝ)
  (hb : α ≤ rate/4)

local notation "μ₀[" i "]" => cirEnergyMeasure ν rate (i:ℝ) false
local notation "V₀[" i "]" => (cirClosedEnergyGraph ν rate (μ₀[i]) : Type)
local notation "S₀[" i "]" => cirClosedEnergyGraph_component ν rate (μ₀[i]) 0
local notation "X₀[" i "]" => cirClosedEnergyGraph_component ν rate (μ₀[i]) 1
local notation "P₀" => cirClosedEnergyGraph_changeCenter ν₀ hr (j:ℝ) (k:ℝ) false
local notation "L[" i "]" => cirMovingRankSection hν hr (i:ℝ) b α (by linarith)
local notation "A[" i "]" => cirMovingRankObservation hν hr (i:ℝ) false 0 le_rfl
local notation "D[" i "]" => cirMovingStateMoment hν hr (i:ℝ) false 0 le_rfl
local notation "R[" i "," d "]" => cirMovingStateRankLift hν hr (i:ℝ) b d α hb
local notation "F[" i "," d "]" => cirMovingPhysicalRank hν hr (i:ℝ) b s d α hb
local notation "U[" i "," d "]" => cirMovingPhysicalRankLoad hν hr (i:ℝ) b s d α hb

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) b)] in
theorem cirMovingPhysicalRank_changeCenter (hd : CIRMovingRelatedDrifts j k d e) (u : V₀[j]) :
    F[k,e] (P₀ u) =ᵐ[μ[j]] F[j,d] u := by
  let f := A[j] (X₀[j] u)
  let f' := A[k] (X₀[k] (P₀ u))
  let g := D[j] (S₀[j] u)
  let g' := D[k] (S₀[k] (P₀ u))
  let a := s.halfMap (μ[j]) (L[j] f)
  let a' := s.halfMap (μ[k]) (L[k] f')
  have hf : ∀ᵐ z ∂μ[j], f' z.1 = f z.1 := cirEnergyMeasure_ae_of_price ν rate (j:ℝ) b
    (p := fun x => f' x = f x) (cirMovingRankObservation_changeCenter hν hr j k false 0 le_rfl u)
  have hg : ∀ᵐ z ∂μ[j], g' z.1 = g z.1 := cirEnergyMeasure_ae_of_price ν rate (j:ℝ) b
    (p := fun x => g' x = g x) (cirMovingStateMoment_changeCenter hν hr j k false 0 le_rfl u)
  have hc : α < rate := by linarith
  filter_upwards [Lp.coeFn_add a (R[j,d] g),(ac).ae_le (Lp.coeFn_add a' (R[k,e] g')),
    s.halfMap_ae (μ[j]) (L[j] f),(ac).ae_le (s.halfMap_ae (μ[k]) (L[k] f')),
    cirMovingRankSection_ae hν hr (j:ℝ) b α hc f,
    (ac).ae_le (cirMovingRankSection_ae hν hr (k:ℝ) b α hc f'),
    cirMovingStateRankLift_ae hν hr (j:ℝ) b d α hb g,
    (ac).ae_le (cirMovingStateRankLift_ae hν hr (k:ℝ) b e α hb g'),hf,hg]
      with z h₀ h₁ a₀' a₁' e₀ e₁ p₀ p₁ hf' hg'
  change a z = _ at a₀'
  change a' z = _ at a₁'
  change (a' + R[k,e] g' : H[k]) z = (a + R[j,d] g : H[j]) z
  rw [h₀,h₁,Pi.add_apply,Pi.add_apply,a₀',a₁',e₀,e₁,p₀,p₁,hf',hg',hd.cross,hd.drift]

theorem cirMovingPhysicalRankLoad_changeCenter (hd : CIRMovingRelatedDrifts j k d e) (u : V₀[j]) (v : V[k]) :
    U[k,e] (P₀ u) v = U[j,d] u (Q v) := by
  rw [cirMovingPhysicalRankLoad_apply,cirMovingPhysicalRankLoad_apply]
  exact cirMovingCenter_inner hν hr j k b _ _ _ _
    (cirMovingPhysicalRank_changeCenter hν hr j k b s α hb hd u)
    (cirMovingCenterTest_horizontal hν hr j k b hd v)

end DufetelleMath.MathematicalFinance
