/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantMarginalGraph
import Foundations.Analysis.TimeGraphBoundedSection
import Foundations.Analysis.FixedPivotEmbedding

/-! Splitting the light CIR time-energy graph into its marginal and centered parts. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTimeMarginalGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTimeMarginalGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Set.Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K" => cirConstantMarginalGraph hν hr j false
local notation "W" => (K : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "P" => cirClosedConstantMeanLift hν hr j false
local notation "p" => cirConstantMarginalProjection hν hr j false
local notation "i" => (K).subtypeL
local notation "π" => cirClosedEnergyMarginal hν hr j false
local notation "R" => (ContinuousLinearMap.compL ℝ W V ℝ).flip i
local notation "L" => (ContinuousLinearMap.compL ℝ V W ℝ).flip p
noncomputable local instance cirTimeMarginalFixedGroup : NormedAddCommGroup W := (K).normedAddCommGroup
noncomputable local instance cirTimeMarginalFixedSpace : NormedSpace ℝ W := (K).normedSpace

private noncomputable def cirMarginalPhysicalMass : W →L[ℝ] W →L[ℝ] ℝ :=
  let H := Lp ℝ 2 μe
  let X : W →L[ℝ] H := (S).comp i
  (((ContinuousLinearMap.compL ℝ W H ℝ).flip X).comp (innerSL ℝ)).comp X

local notation "Js" => cirMarginalPhysicalMass hν hr j

/-- The factor-constant pivot measured in the full product agrees with the
scalar price pivot, using that the original gamma law has mass one. -/
theorem cirConstantMarginalGraph_light_mass_eq (u v : W) :
    Js u v = hilbertPivotMass ((π).comp i) u v := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let γ := gammaMeasure ν rate
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let _ : IsLocallyFiniteMeasure w := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have he : μe = w.prod γ := by
    change w.prod (γ.withDensity _) = _
    simp
  have ha (x : W) : S x.val =ᵐ[μe] fun z => π x.val z.1 :=
    cirConstantMarginalGraph_component_ae hν hr j false x 0
  change inner ℝ (S u.val) (S v.val) = hilbertPivotMass ((π).comp i) u v
  rw [hilbertPivotMass_apply,L2.inner_def,L2.inner_def]
  simp only [ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,Real.inner_apply]
  calc
    _ = ∫ z : ℝ × ℝ, π u.val z.1 * π v.val z.1 ∂μe := by
      apply integral_congr_ae
      filter_upwards [ha u,ha v] with z h₁ h₂
      rw [h₁,h₂]
    _ = ∫ z : ℝ × ℝ, (π u.val z.1 * π v.val z.1) * (1 : ℝ) ∂w.prod γ := by
      simpa only [mul_one] using congrArg (fun m => ∫ z : ℝ × ℝ, π u.val z.1 * π v.val z.1 ∂m) he
    _ = _ := by
      rw [integral_prod_mul (fun x => π u.val x*π v.val x) (fun _ : ℝ => (1 : ℝ))]
      simp
      rfl

private theorem cirConstantMarginalMass_projection : (Js).comp p = (R).comp J := by
  ext u v : 2
  change J (P u) v.val = J u v.val
  have hz : π (u-P u) = 0 := by
    rw [map_sub,cirClosedConstantMeanLift_marginal,sub_self]
  have ho := cirClosedConstantMeanLift_light_pivot_orthogonal hν hr j (u-P u) v.val hz
  rw [(mem_cirConstantMarginalGraph_iff hν hr j false _).mp v.property] at ho
  change J (u-P u) v.val = 0 at ho
  rw [map_sub,sub_apply,sub_eq_zero] at ho
  exact ho.symm

private theorem cirConstantMarginalMass_section : (J).comp i = (L).comp Js := by
  ext u v : 2
  have e := DFunLike.congr_fun (DFunLike.congr_fun
    (cirConstantMarginalMass_projection hν hr j) v) u
  change J (P v) u.val = J v u.val at e
  change J u.val v = J u.val (P v)
  rw [hilbertPivotMass_apply,hilbertPivotMass_apply]
  rw [real_inner_comm (S v) (S u.val),real_inner_comm (S (P v)) (S u.val)]
  exact e.symm

private theorem cirConstantMarginalDual_section : (R).comp L = ContinuousLinearMap.id ℝ (W →L[ℝ] ℝ) := by
  ext f x : 2
  have hx := DFunLike.congr_fun (cirConstantMarginalProjection_section hν hr j false) x
  change f (p x.val) = f x
  exact congrArg f hx

/-- Bounded decomposition into the closed scalar marginal time graph and the
kernel of its projection from the full light time-energy graph. -/
noncomputable def cirLightTimeEnergyGraph_marginalSplit :=
  zeroTraceTimeGraph_boundedSectionSplit (μ := τ) J Js 0 p i R L
    (cirConstantMarginalMass_projection hν hr j) (cirConstantMarginalMass_section hν hr j)
    (cirConstantMarginalProjection_section hν hr j false) (cirConstantMarginalDual_section hν hr j)

end DufetelleMath.MathematicalFinance
