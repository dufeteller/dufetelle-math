/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenterForms

/-! Transport of the centered solution in the light zero-trace
graph. This includes the weak time derivative, with the dual action. -/
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

variable {ν rate a₀ a₁ r B T ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℤ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d e : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "ν₀" => lt_trans zero_lt_one hν
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "μ[" i "," b "]" => cirEnergyMeasure ν rate (i:ℝ) b
local notation "V[" i "," b "]" => (cirClosedEnergyGraph ν rate (μ[i,b]) : Type)
local notation "J[" i "," b "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate (μ[i,b]) 0)
local notation "G[" i "," b "]" => (zeroTraceTimeGraph (μ := τ) (J[i,b]) 0 : Type)
local notation "Y[" i "," b "]" => (Lp ((V[i,b]) →L[ℝ] ℝ) 2 τ)
local notation "P[" b "]" => cirClosedEnergyGraph_changeCenter ν₀ hr (j:ℝ) (k:ℝ) b
local notation "Q[" b "]" => cirEnergyGraph_changeCenterTestAdjoint hν hr (j:ℝ) (k:ℝ) b
local notation "D[" b "]" => cirEnergyGraph_changeCenterDual hν hr (j:ℝ) (k:ℝ) b
local notation "Z[" b "]" => cirZeroTraceTimeGraph_changeCenter (T := T) hν hr j k b
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "A[" i "," d "]" => cirMovingLightLocalPath hν hr i s d (ξ := ξ)
local notation "U[" i "," d "]" => cirMovingFreeLightForm hν hr i s d hT'
local notation "F[" i "," d "]" => cirMovingLightRankPath hν hr i s d hT'
local notation "A₁[" i "," d "]" => cirMovingHeavyForm hν hr i s d hT'
local notation "F₁[" i "," d "]" => cirMovingHeavyRankPath hν hr i s d hT'
local notation "Sol[" i "," d "]" => IsCIRMovingLightSolution hν hr i s d hT hT'
local notation "Src[" i "]" => IsCIRMovingCenteredLoad hν hr i s hT hT'
local notation "Hvy[" i "," d "]" => IsForcedOrbitSolution hT (J[i,true]) (A₁[i,d]) (F₁[i,d])

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)] in
def HasCIRMovingLightTransport : Prop :=
  ∀ (f : Y[j,false]) (g : Y[k,false]) (u : G[j,false]),
    g = (D[false]).compLpL 2 τ f → Sol[j,d] f u → Sol[k,e] g (Z[false] u)

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)] in
theorem cirMovingLightTransport (hd : ∀ t, CIRMovingRelatedDrifts j k (d t) (e t)) :
    HasCIRMovingLightTransport hν hr j k s d e hT hT' := by
  intro f g u hg hu
  have hs : (Z[false] u).val.1 =ᵐ[τ] fun t => P[false] (u.val.1 t) :=
    (P[false]).coeFn_compLpL u.val.1
  have ht : (Z[false] u).val.2 =ᵐ[τ] fun t => D[false] (u.val.2 t) :=
    (D[false]).coeFn_compLpL u.val.2
  have hf : g =ᵐ[τ] fun t => D[false] (f t) := Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun t => congrArg (fun w : Y[k,false] => w t) hg))
    ((D[false]).coeFn_compLpL f)
  constructor
  · filter_upwards [hu.1,hs] with t hc hv
    let t' := π₀ t
    have ha := cirMovingCommonTilt_range hν hr (s t') t'.2.1 (t'.2.2.trans hT')
    have hm := cirMovingCenter_projection_zero hν hr j k false (R-L*t') ha.1.le (u.val.1 t) hc
    exact (congrArg (fun z => cirConstantMarginalProjection hν hr (k:ℝ) false
      (cirMovingTestPath hν hr k s hT' t' z)) hv).trans hm
  · filter_upwards [hu.2,hs,ht,hf] with t hv hs' ht' hf'
    have ha := cirMovingFreeLightForm_changeCenter hν hr j k s d e hT' hd (π₀ t) (u.val.1 t)
    have h₁ := (congrArg (U[k,e] (π₀ t)) hs').trans ha
    exact hf'.trans (((congrArg (D[false]) hv).trans (map_add (D[false]) _ _)).trans
      (congrArg₂ (· + ·) ht' h₁).symm)

end DufetelleMath.MathematicalFinance
