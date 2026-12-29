/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFullCenterRank
import DufetelleMath.MathematicalFinance.CIRMovingCenterForms
import DufetelleMath.MathematicalFinance.CIRMovingCenterState
import DufetelleMath.MathematicalFinance.CIRMovingFullRank

/-! Physical deviation and feedback commute with a change of price center. -/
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

variable (hd : ∀ t, CIRMovingRelatedDrifts j k (d t) (e t))

local notation "E[" i "]" => cirMovingPhysicalDeviation hν hr i s hT'
local notation "T₁[" i "]" => cirMovingTestPath hν hr i s hT'

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)] in
theorem cirMovingPhysicalDeviation_changeCenter (t : Θ) (u : V[j,false]) :
    E[k] t (P[false] u) = P[false] (E[j] t u) := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  have h₁ : T₁[k] t (P[false] u) = P[false] (T₁[j] t u) :=
    cirMovingCenter_inverseTilt hν hr j k false (R-L*t) ht.1.le u
  let m := cirClosedConstantMeanLift hν hr (k:ℝ) false
  let w := T₁[j] t u
  have h₂ := DFunLike.congr_fun (cirClosedConstantMeanLift_comp_changeCenter hν hr
    (j:ℝ) (k:ℝ) false) w
  exact (congrArg₂ (· - ·) h₁ ((congrArg m h₁).trans h₂)).trans
    (map_sub (P[false]) w (cirClosedConstantMeanLift hν hr (j:ℝ) false w)).symm

include hd in
omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)] in
theorem cirMovingLightLocalPath_changeCenter (t : Θ) (u : V[j,false]) :
    A[k,e] t (P[false] u) = D[false] (A[j,d] t u) := by
  ext v
  change A[k,e] t (P[false] u) v = A[j,d] t u (Q[false] v)
  simp only [cirMovingLightLocalPath,add_apply,smul_apply]
  rw [cirMovingLocalForm_changeCenter hν hr j k false (s t) ξ (R-L*t) (hd t),
    cirMovingTailPotential_changeCenter]

include hd in
omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)] in
theorem cirMovingFullLightRank_changeCenter (t : Θ) (u : V[j,false]) :
    F[k,e] t (P[false] u) = D[false] (F[j,d] t u) := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  let B₀ := cirMovingMarginalRank hν hr k s e hT' t
  refine (cirMovingFullLightRank_apply hν hr k s e hT' t (P[false] u)).trans ?_
  refine (congrArg B₀ (cirMovingPhysicalDeviation_changeCenter hν hr j k s hT' t u)).trans ?_
  refine Eq.trans ?_ (congrArg (D[false]) (cirMovingFullLightRank_apply hν hr j s d hT' t u).symm)
  exact ContinuousLinearMap.ext (cirMovingPhysicalRankLoad_changeCenter hν hr j k false
    (s t) (R-L*t) ht.2.2.2 (hd t) (E[j] t u))

include hd in
theorem cirMovingFullHeavyRank_changeCenter (t : Θ) (u : V[j,false]) :
    F₁[k,e] t (P[false] u) = D[true] (F₁[j,d] t u) := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  let B₀ := cirMovingPhysicalRankPath hν hr k s e hT' true t
  refine (congrArg B₀ (cirMovingPhysicalDeviation_changeCenter hν hr j k s hT' t u)).trans ?_
  exact ContinuousLinearMap.ext (cirMovingPhysicalRankLoad_changeCenter hν hr j k true
    (s t) (R-L*t) ht.2.2.2 (hd t) (E[j] t u))

end DufetelleMath.MathematicalFinance
