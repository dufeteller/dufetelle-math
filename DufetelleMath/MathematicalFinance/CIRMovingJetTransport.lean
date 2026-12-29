/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingJetResolution
import DufetelleMath.MathematicalFinance.CIRPairedOrbitSolution
import DufetelleMath.MathematicalFinance.CIRMovingFullCenterForms

/-! The conjugated paired equations are preserved by the same price
center transport that acts on the physical time graphs. -/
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
local notation "H[" i "," b "]" => (Lp ℝ 2 (μ[i,b]) : Type)
local notation "N[" i "," b "]" => (Lp ((H[i,b]) × (H[i,b])) 2 τ)
local notation "A₀[" i "," d "]" => cirMovingLightDiagonal hν hr i s d hT'
local notation "Load[" i "," d "," b "]" => cirMovingFluxPath (a₀ := a₀) (a₁ := a₁) (r := r) (ξ := ξ) hν hr i b d
local notation "Pair[" i "," d "]" => IsPairedOrbitSolution hT (J[i,false]) (J[i,true]) (A₀[i,d]) (A₁[i,d])
  (Load[i,d,false]) (Load[i,d,true]) (F₁[i,d])

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) true)] in
theorem cirMovingLightDiagonal_changeCenter (hd : ∀ t, CIRMovingRelatedDrifts j k (d t) (e t))
    (t : Θ) (u : V[j,false]) :
    A₀[k,e] t (P[false] u) = D[false] (A₀[j,d] t u) :=
  (congrArg₂ (· - ·)
    (cirMovingLightLocalPath_changeCenter hν hr j k s d e (ξ := ξ) hd t u)
    (cirMovingFullLightRank_changeCenter hν hr j k s d e hT' hd t u)).trans
      (map_sub (D[false]) (A[j,d] t u) (F[j,d] t u)).symm

def CIRMovingJetTransport : Prop :=
  ∀ (f : N[j,false]) (g : N[j,true]) (f' : N[k,false]) (g' : N[k,true])
    (u : G[j,false]) (v : G[j,true]),
    (∀ᵐ t ∂τ, (f t).1 =ᵐ[μ[j,false]] (f' t).1 ∧ (f t).2 =ᵐ[μ[j,false]] (f' t).2) →
    (∀ᵐ t ∂τ, (g t).1 =ᵐ[μ[j,true]] (g' t).1 ∧ (g t).2 =ᵐ[μ[j,true]] (g' t).2) →
    Pair[j,d] f g u v → Pair[k,e] f' g' (Z[false] u) (Z[true] v)

theorem cirMovingJetTransport (hd : ∀ t, CIRMovingRelatedDrifts j k (d t) (e t)) :
    CIRMovingJetTransport hν hr j k s d e hT hT' := by
  intro f g f' g' u v hf hg he
  have hx : (Z[false] u).val.1 =ᵐ[τ] fun t => P[false] (u.val.1 t) :=
    (P[false]).coeFn_compLpL u.val.1
  have hy : (Z[true] v).val.1 =ᵐ[τ] fun t => P[true] (v.val.1 t) :=
    (P[true]).coeFn_compLpL v.val.1
  have hu : (Z[false] u).val.2 =ᵐ[τ] fun t => D[false] (u.val.2 t) :=
    (D[false]).coeFn_compLpL u.val.2
  have hv : (Z[true] v).val.2 =ᵐ[τ] fun t => D[true] (v.val.2 t) :=
    (D[true]).coeFn_compLpL v.val.2
  filter_upwards [he,hx,hy,hu,hv,hf,hg] with t eq x y r₀ r₁ p q
  let z := π₀ t
  have hl := (congrArg (A₀[k,e] z) x).trans
    (cirMovingLightDiagonal_changeCenter hν hr j k s d e hT' hd z (u.val.1 t))
  have hh := (congrArg (A₁[k,e] z) y).trans
    (cirMovingHeavyForm_changeCenter hν hr j k s d e hT' hd z (v.val.1 t))
  have hrk := (congrArg (F₁[k,e] z) x).trans
    (cirMovingFullHeavyRank_changeCenter hν hr j k s d e hT' hd z (u.val.1 t))
  have h₀ := cirMovingFluxLoad_changeCenter hν hr j k false (hd z) (R-L*z)
    (f t) (f' t) p.1.symm p.2.symm
  have h₁ := cirMovingFluxLoad_changeCenter hν hr j k true (hd z) (R-L*z)
    (g t) (g' t) q.1.symm q.2.symm
  constructor
  · refine (congrArg₂ (· + ·) r₀ hl).trans ?_
    exact ((map_add (D[false]) _ _).symm.trans (congrArg (D[false]) eq.1)).trans h₀.symm
  · refine (congrArg₂ (· + ·) r₁ hh).trans ?_
    refine ((map_add (D[true]) _ _).symm.trans (congrArg (D[true]) eq.2)).trans ?_
    exact (map_add (D[true]) _ _).trans (congrArg₂ (· + ·) h₁ hrk).symm

end DufetelleMath.MathematicalFinance
