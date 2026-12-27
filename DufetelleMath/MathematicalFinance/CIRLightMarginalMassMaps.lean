/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeGraphMarginalSplit
import DufetelleMath.MathematicalFinance.CIRScalarMarginalInverse
import DufetelleMath.MathematicalFinance.CIRCenteredEvolutionFullExtension
import DufetelleMath.MathematicalFinance.CIRCenteredFluxPriceRestriction

/-! Spatial and dual maps for the scalar and centered light CIR equations. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLightMarginalMassMapsGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLightMarginalMassMapsSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K₀" => cirConstantMarginalGraph hν hr j false
local notation "K₁" => cirCenteredGraphSubmodule hν hr j false
local notation "V₀" => (K₀ : Type)
local notation "V₁" => (K₁ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "J₀" => cirScalarMarginalMass hν hr j
local notation "J₁" => cirCenteredGraphMass hν hr j false
local notation "P" => cirClosedConstantMeanLift hν hr j false
local notation "p₀" => cirConstantMarginalProjection hν hr j false
local notation "p₁" => cirClosedConstantCenter hν hr j false
local notation "i₀" => (K₀).subtypeL
local notation "i₁" => (K₁).subtypeL
local notation "π" => cirClosedEnergyMarginal hν hr j false
local notation "r₁" => cirCenteredFluxSourceRestriction hν hr j false
local notation "l₁" => cirLightCenteredSourceLift hν hr j

/-- Restrict a full dual load to the factor-constant tests. -/
noncomputable def cirLightMarginalSourceRestriction : (V →L[ℝ] ℝ) →L[ℝ] (V₀ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ V₀ V ℝ).flip i₀

/-- Extend a scalar load by evaluating the marginal of each full test. -/
noncomputable def cirLightMarginalSourceLift : (V₀ →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ V V₀ ℝ).flip p₀

local notation "r₀" => cirLightMarginalSourceRestriction hν hr j
local notation "l₀" => cirLightMarginalSourceLift hν hr j

/-- Restricting the full time mass to scalar tests projects the trial
state to its physical marginal. -/
theorem cirLightMarginalMass_projection : (J₀).comp p₀ = (r₀).comp J := by
  ext u v : 2
  have hm : J₀ (p₀ u) v = J (p₀ u).val v.val :=
    (cirConstantMarginalGraph_light_mass_eq hν hr j (p₀ u) v).symm
  change J₀ (p₀ u) v = J u v.val
  rw [hm]
  have hv := (mem_cirConstantMarginalGraph_iff hν hr j false _).mp v.property
  have hu : π (u-P u) = 0 := by rw [map_sub,cirClosedConstantMeanLift_marginal,sub_self]
  have ho := cirClosedConstantMeanLift_light_pivot_orthogonal hν hr j (u-P u) v.val hu
  rw [hv] at ho
  change J (u-P u) v.val = 0 at ho
  rw [map_sub,sub_apply,sub_eq_zero] at ho
  exact ho.symm

/-- The extension of scalar mass tests agrees with the full mass of the
constant marginal lift. -/
theorem cirLightMarginalMass_section : (J).comp i₀ = (l₀).comp J₀ := by
  ext u v : 2
  have h := DFunLike.congr_fun (DFunLike.congr_fun (cirLightMarginalMass_projection hν hr j) v) u
  change J₀ (p₀ v) u = J v u.val at h
  change J u.val v = J₀ u (p₀ v)
  rw [cirScalarMarginalMass_apply,hilbertPivotMass_apply] at h ⊢
  let S₀ := (π).comp (K₀).subtypeL
  calc
    inner ℝ (S u.val) (S v) = inner ℝ (S v) (S u.val) := real_inner_comm _ _
    _ = inner ℝ (S₀ (p₀ v)) (S₀ u) := h.symm
    _ = inner ℝ (S₀ u) (S₀ (p₀ v)) := real_inner_comm _ _

/-- Testing against centered functions factors through the centered
projection of the full mass. -/
theorem cirLightCenteredMass_projection : (J₁).comp p₁ = (r₁).comp J := by
  ext u v : 2
  have h := DFunLike.congr_fun (DFunLike.congr_fun (cirLightCenteredMass_comp_subtype hν hr j) v) u
  change J v.val u = J₁ v (p₁ u) at h
  change J₁ (p₁ u) v = J u v.val
  rw [cirCenteredGraphMass_apply,hilbertPivotMass_apply] at h ⊢
  let S₁ := cirCenteredGraphState hν hr j false
  calc
    inner ℝ (S₁ (p₁ u)) (S₁ v) = inner ℝ (S₁ v) (S₁ (p₁ u)) := real_inner_comm _ _
    _ = inner ℝ (S v.val) (S u) := h.symm
    _ = inner ℝ (S u) (S v.val) := real_inner_comm _ _

/-- The two projected spatial states reconstruct the original full state. -/
theorem cirLightMarginalCentered_reconstruct (u : V) : i₀ (p₀ u)+i₁ (p₁ u) = u := by
  change P u+(u-P u) = u
  abel

/-- Restricting a full dual load to both kinds of tests and extending them
by their corresponding projections reconstructs the load. -/
theorem cirLightMarginalCenteredSource_reconstruct (f : V →L[ℝ] ℝ) :
    l₀ (r₀ f)+l₁ (r₁ f) = f := by
  ext v : 1
  change f (P v)+f (v-P v) = f v
  rw [← map_add,add_comm,sub_add_cancel]

end DufetelleMath.MathematicalFinance
