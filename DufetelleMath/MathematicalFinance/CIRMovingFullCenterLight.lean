/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFullCenterForms

/-! Transport of the light equation before taking any marginal. -/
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
local notation "F[" i "," d "]" => cirMovingFullLightRank hν hr i s d hT'
local notation "A₁[" i "," d "]" => cirMovingHeavyForm hν hr i s d hT'
local notation "F₁[" i "," d "]" => cirMovingFullRankPath hν hr i s d hT' true
local notation "Sol[" i "," d "]" => IsCIRMovingFullLightSolution hν hr i s d hT hT'
local notation "Src[" i "]" => IsCIRMovingCenteredLoad hν hr i s hT hT'
local notation "Hvy[" i "," d "]" => IsForcedOrbitSolution hT (J[i,true]) (A₁[i,d]) (F₁[i,d])

def HasCIRMovingFullLightTransport : Prop :=
  ∀ (f : Y[j,false]) (g : Y[k,false]) (u : G[j,false]),
    g = (D[false]).compLpL 2 τ f → Sol[j,d] f u → Sol[k,e] g (Z[false] u)

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)] in
theorem cirMovingFullLightTransport (hd : ∀ t, CIRMovingRelatedDrifts j k (d t) (e t)) :
    HasCIRMovingFullLightTransport hν hr j k s d e hT hT' := by
  intro f g u hg hv
  have hs : (Z[false] u).val.1 =ᵐ[τ] fun t => P[false] (u.val.1 t) :=
    (P[false]).coeFn_compLpL u.val.1
  have ht : (Z[false] u).val.2 =ᵐ[τ] fun t => D[false] (u.val.2 t) :=
    (D[false]).coeFn_compLpL u.val.2
  have hf : g =ᵐ[τ] fun t => D[false] (f t) := Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun t => congrArg (fun w : Y[k,false] => w t) hg))
    ((D[false]).coeFn_compLpL f)
  filter_upwards [hv,hs,ht,hf] with t hv' hs' ht' hf'
  have ha := cirMovingLightLocalPath_changeCenter hν hr j k s d e hd (ξ := ξ) (π₀ t) (u.val.1 t)
  have hrk := cirMovingFullLightRank_changeCenter hν hr j k s d e hT' hd (π₀ t) (u.val.1 t)
  have h₁ := (congrArg (A[k,e] (π₀ t)) hs').trans ha
  have h₂ := (congrArg (F[k,e] (π₀ t)) hs').trans hrk
  refine (congrArg₂ (· + ·) hf' h₂).trans ?_
  refine ((map_add (D[false]) _ _).symm.trans ?_)
  exact ((congrArg (D[false]) hv').trans (map_add (D[false]) _ _)).trans
    (congrArg₂ (· + ·) ht' h₁).symm

end DufetelleMath.MathematicalFinance
