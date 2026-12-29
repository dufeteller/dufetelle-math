/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarginalSource
import DufetelleMath.MathematicalFinance.CIRMovingLightLocal
import DufetelleMath.MathematicalFinance.CIRMovingPhysicalRankInput

/-! Removal of the scalar part from the rank feedback in the full
conjugated light equation. The displayed equation has no penalty. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
attribute [local instance] cirScalarMarginalFixedGroup cirScalarMarginalFixedSpace

variable {ν rate a₀ a₁ r B ξ T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]

local notation "μe" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) false
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
variable (s : Icc (0 : ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0 : ℝ) T → CIRMovingDriftAt B) (hT : 0 ≤ T)
  (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)

local notation "A" => cirMovingLightPath hν hr j s d hT'
local notation "D" => cirMovingTestPath hν hr j s hT'
local notation "W" => cirConstantMarginalGraph hν hr (j : ℝ) false
local notation "Q" => cirConstantMarginalProjection hν hr (j : ℝ) false
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "b" => cirMovingMarginalDamping hν hr a₀ a₁ r B ξ
local notation "U" => (W : Type)
local notation "J₀" => cirScalarMarginalMass hν hr (j:ℝ)
local notation "G₀" => zeroTraceTimeGraph (μ := τ) J₀ 0
local notation "C" => (L/2) • P
local notation "M" => (cirClosedEnergyMarginal hν hr (j:ℝ) false).comp (W).subtypeL

local notation "F" => cirMovingLightRankPath hν hr j s d hT'
local notation "H" => cirMovingLightLocalPath hν hr j s d (ξ := ξ)
local notation "A₀" => cirMovingFreeLightForm hν hr j s d hT'
local notation "K" => cirMovingPenaltySource hν hr j s hT'
local notation "N" => cirMovingMarginalSource hν hr j s d hT'
local notation "F₀" => cirMovingMarginalRank hν hr j s d hT'

/-- The feedback is evaluated on the centered part of the physical
field, using the original gamma law. -/
noncomputable def cirMovingFullLightRank (t : Θ) : V →L[ℝ] Y :=
  F t - (F₀ t).comp ((W).subtypeL.comp ((Q).comp (D t)))

local notation "F₁" => cirMovingFullLightRank hν hr j s d hT'

theorem cirMovingFullLightRank_apply (t : Θ) (u : V) :
    F₁ t u = F₀ t (D t u - (Q (D t u)).val) := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  have hf : F₀ t (D t u) = F t u := by
    ext v
    exact congrArg (fun z => inner ℝ z
      (cirClosedEnergyGraph_component ν rate μe 1 v +
        cirMovingPriceCorrection hν hr (j:ℝ) false (d t) v))
      (cirMovingPhysicalRank_inverseTilt hν hr false (s t) (d t) (R-L*t)
        ht.1.le ht.2.2.2 j u)
  rw [map_sub,hf]
  rfl

theorem cirMovingLightPath_split (t : Θ) (u : V) :
    A t u = A₀ t u + K t (Q (D t u)) := rfl

def IsCIRMovingFullLightSolution (f : Lp Y 2 τ) (u : G) : Prop :=
  IsForcedOrbitSolution hT J H F₁ f u.val.1 u

private theorem remove_penalty {E : Type*} [AddCommGroup E] (f r g a k m : E) :
    f + (k-m) = g + (a+k) ↔ f + (r-m) = g + (a+r) := by
  rw [← sub_eq_zero,← sub_eq_zero (a := f+(r-m))]
  abel_nf

private theorem penalty_step {E : Type*} [AddCommGroup E] {n l h : E}
    (f g r k m y : E) (hn : n = k-m) (hl : l = y+k) (hh : h = y+r) :
    f + n = g + l ↔ f + (r-m) = g+h := by
  rw [hn,hl,hh]
  exact remove_penalty f r g y k m

def CIRMovingFullLightSolutionIff : Prop :=
  ∀ (f : Lp Y 2 τ) (u : G) (l : G₀),
    IsCIRMovingMarginalGraph hν hr j s hT hT' u l →
    (IsForcedOrbitSolution hT J A N f l.val.1 u ↔ IsCIRMovingFullLightSolution hν hr j s d hT hT' f u)

theorem cirMovingFullLightSolution_of_observation :
    CIRMovingFullLightSolutionIff hν hr j s d hT hT' := by
  intro f u l hl
  apply Filter.eventually_congr
  filter_upwards [hl] with t ht
  let z := π₀ t
  let x := u.val.1 t
  let y := Q (D z x)
  have he := congrArg (N z) ht.1
  exact penalty_step (f t) (u.val.2 t) (F z x) (K z y) (F₀ z y.val) (A₀ z x) he
    (cirMovingLightPath_split hν hr j s d hT' z x)
    (cirMovingLightLocalPath_split hν hr j s d hT' z x)

end DufetelleMath.MathematicalFinance
