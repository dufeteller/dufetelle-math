/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLightLocal

/-! Continuity on every vector and uniform operator bounds for the
light local operator and its prescribed rank correction. -/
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
local notation "A" => cirMovingLightLocalPath hν hr j s d (ξ := ξ)
local notation "F" => cirMovingLightRankPath hν hr j s d hT'
local notation "K" => cirMovingRankLoadBudget hν hr false a₁ B
local notation "C" => cirMovingLightFormBudget hν hr a₀ a₁ r B ξ

include hT in
theorem continuous_cirMovingLightRankPath_apply (h : HasCIRMovingPricePath s d) (u : V) :
    Continuous (fun t => F t u) := by
  let α (t : Θ) := R-L*(t:ℝ)
  have hc : Continuous α :=
    continuous_const.sub (continuous_const.mul continuous_subtype_val)
  have ht (t : Θ) := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact continuous_cirMovingRankLoad_apply hν hr (j:ℝ) false
    (fun t => (ht t).1.le) (fun t => (ht t).2.2.2) h ⟨0,le_rfl,hT⟩ hc u

include hT hT' in
theorem continuous_cirMovingLightLocalPath_apply (h : HasCIRMovingPricePath s d) (u : V) :
    Continuous (fun t => A t u) := by
  let α (t : Θ) := R-L*(t:ℝ)
  have hc : Continuous α :=
    continuous_const.sub (continuous_const.mul continuous_subtype_val)
  have ht (t : Θ) := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  have hu : Continuous (fun t => U t u) :=
    (continuous_cirMovingCorrectedForm_light hν hr j ξ α
      (fun t => (ht t).1.le) (fun t => (ht t).2.2.2) h ⟨0,le_rfl,hT⟩ hc u).add
      (continuous_const (y := (L/2) • (P u)))
  exact (hu.add (continuous_cirMovingLightRankPath_apply hν hr j s d hT hT' h u)).congr
    fun t => (cirMovingLightLocalPath_split hν hr j s d hT' t u).symm

noncomputable local instance cirMovingLightLocalFormGroup : NormedAddCommGroup (V →L[ℝ] Y) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

theorem norm_cirMovingLightRankPath_le (t : Θ) : ‖F t‖ ≤ K := by
  have ht := cirMovingCommonTilt_range hν hr (s t) t.2.1 (t.2.2.trans hT')
  exact norm_cirMovingRankLoad_le hν hr (j:ℝ) false (s t) (d t) (R-L*t) ht.1.le ht.2.2.2

include hT' in
theorem norm_cirMovingLightLocalPath_le (t : Θ) : ‖A t‖ ≤ C + K := by
  have he : A t = U t + F t := ContinuousLinearMap.ext
    (cirMovingLightLocalPath_split hν hr j s d hT' t)
  have hu : ‖U t‖ ≤ C := norm_cirMovingLightForm_le hν hr j (s t) (d t)
    t.2.1 (t.2.2.trans hT')
  rw [he]
  exact (norm_add_le (U t) (F t)).trans (add_le_add hu (norm_cirMovingLightRankPath_le hν hr j s d hT' t))

end DufetelleMath.MathematicalFinance
