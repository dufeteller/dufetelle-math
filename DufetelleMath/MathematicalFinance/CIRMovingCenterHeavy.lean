/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenterForms

/-! The time derivative and the two moments in the prescribed heavy
forcing transport by the same time-independent adjoint. -/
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

def HasCIRMovingHeavyTransport : Prop :=
  ∀ (f : Y[j,true]) (g : Y[k,true]) (u : G[j,false]) (v : G[j,true]),
    g = (D[true]).compLpL 2 τ f → Hvy[j,d] f u.val.1 v →
      Hvy[k,e] g (Z[false] u).val.1 (Z[true] v)

theorem cirMovingHeavyTransport (hd : ∀ t, CIRMovingRelatedDrifts j k (d t) (e t)) :
    HasCIRMovingHeavyTransport hν hr j k s d e hT hT' := by
  intro f g u v hg hv
  have hx : (Z[false] u).val.1 =ᵐ[τ] fun t => P[false] (u.val.1 t) :=
    (P[false]).coeFn_compLpL u.val.1
  have hs : (Z[true] v).val.1 =ᵐ[τ] fun t => P[true] (v.val.1 t) :=
    (P[true]).coeFn_compLpL v.val.1
  have ht : (Z[true] v).val.2 =ᵐ[τ] fun t => D[true] (v.val.2 t) :=
    (D[true]).coeFn_compLpL v.val.2
  have hf : g =ᵐ[τ] fun t => D[true] (f t) := Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun t => congrArg (fun w : Y[k,true] => w t) hg))
    ((D[true]).coeFn_compLpL f)
  filter_upwards [hv,hx,hs,ht,hf] with t hv' hx' hs' ht' hf'
  have ha := cirMovingHeavyForm_changeCenter hν hr j k s d e hT' hd (π₀ t) (v.val.1 t)
  have hrk := cirMovingHeavyRankPath_changeCenter hν hr j k s d e hT' hd (π₀ t) (u.val.1 t)
  have h₁ := (congrArg (A₁[k,e] (π₀ t)) hs').trans ha
  have h₂ := (congrArg (F₁[k,e] (π₀ t)) hx').trans hrk
  refine (congrArg₂ (· + ·) hf' h₂).trans ?_
  refine ((map_add (D[true]) _ _).symm.trans ?_)
  exact ((congrArg (D[true]) hv').trans (map_add (D[true]) _ _)).trans
    (congrArg₂ (· + ·) ht' h₁).symm

end DufetelleMath.MathematicalFinance
