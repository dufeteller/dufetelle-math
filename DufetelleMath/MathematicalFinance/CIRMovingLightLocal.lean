/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLightSolution
import DufetelleMath.MathematicalFinance.CIRMovingLocalEnergy
import Foundations.Analysis.ForcedOrbitEquation
import Foundations.Analysis.OrbitUniqueness

/-! The full light solution also solves the local light equation with
prescribed moments. The latter is unique even without centering. -/
open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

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

local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "G" => zeroTraceTimeGraph (μ := τ) J 0
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ
local notation "β" => cirMovingCommonMass hν hr a₀ a₁ r B ξ
local notation "U" => cirMovingFreeLightForm hν hr j s d hT'

noncomputable def cirMovingLightLocalPath (t : Θ) : V →L[ℝ] Y :=
  cirMovingLocalForm hν hr j false (s t) ξ (d t) (R-L*t) + (L/2) • P

noncomputable def cirMovingLightRankPath (t : Θ) : V →L[ℝ] Y :=
  let ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  cirMovingRankLoad hν hr (j : ℝ) false (s t) (d t) (R-L*t) ht.1.le ht.2.2.2

local notation "A" => cirMovingLightLocalPath hν hr j s d (ξ := ξ)
local notation "F" => cirMovingLightRankPath hν hr j s d hT'

theorem cirMovingLightLocalPath_split (t : Θ) (u : V) :
    A t u = U t u + F t u := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  unfold cirMovingLightLocalPath cirMovingFreeLightForm cirMovingLightRankPath
  dsimp only
  rw [add_apply,add_apply,
    cirMovingLocalForm_light hν hr j (s t) ξ (d t) (R-L*t) ht.1.le ht.2.2.2 u,add_right_comm]

include hT' in
theorem cirMovingLightLocalPath_garding (hξ : 0 < ξ) (t : Θ) (u : V) :
    κ/2*‖u‖^2 ≤ A t u u + β*‖S u‖^2 := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact cirMovingLocalForm_uniform hν hr j false (s t) ξ (d t)
    (R-L*t) ht.1.le ht.2.2.2 hξ u

def CIRMovingLightLocalComparison : Prop :=
  ∀ (f : Lp Y 2 τ) (u g : G), IsCIRMovingLightSolution hν hr j s d hT hT' f u →
    (IsForcedOrbitSolution hT J A F f u.val.1 g ↔ g = u)

theorem cirMovingLightLocalComparison (hξ : 0 < ξ) :
    CIRMovingLightLocalComparison hν hr j s d hT hT' := by
  intro f u g hu
  let s₀ := s ⟨0,le_rfl,hT⟩
  have hc : 0 < κ := cirMovingPrincipalCoercivity_pos s₀.positive s₀.gap hξ
  exact forcedOrbit_unique_of_shift S hT A F U (show 0 ≤ β from le_max_left _ _)
    (half_pos hc) (cirMovingLightLocalPath_garding hν hr j s d hT' hξ)
    (cirMovingLightLocalPath_split hν hr j s d hT') f u g hu.2

end DufetelleMath.MathematicalFinance
