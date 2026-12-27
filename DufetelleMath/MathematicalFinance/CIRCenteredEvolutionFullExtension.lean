/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRConstantMeanOrthogonality
import Foundations.Analysis.EvolutionCommutingGraphMap
import DufetelleMath.MathematicalFinance.CIRStationarySpatialRestriction

/-! Extend the light centered CIR evolution using constant factor tests. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLightExtensionNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLightExtensionNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section Light

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μt" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false) : Type)
local notation "U" => (cirCenteredGraphSubmodule hν hr j false : Type)
local notation "p" => Submodule.subtypeL (cirCenteredGraphSubmodule hν hr j false)
local notation "K" => cirCenteredGraphMass hν hr j false
local notation "S" => cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j false) 0
local notation "J" => hilbertPivotMass S

/-- A centered dual source is extended by testing on the test's centered
part. The extension vanishes on the factor-constant lift. -/
noncomputable def cirLightCenteredSourceLift : (U →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ V U ℝ).flip (cirClosedConstantCenter hν hr j false)

local notation "Q" => cirLightCenteredSourceLift hν hr j

/-- The mass pairing extends from centered tests to all tests through the
orthogonal decomposition of the light pivot. -/
theorem cirLightCenteredMass_comp_subtype : (J).comp p = (Q).comp K := by
  ext u v : 2
  change J u.val v = K u (cirClosedConstantCenter hν hr j false v)
  rw [hilbertPivotMass_apply,cirCenteredGraphMass_apply]
  change ⟪S u.val,S v⟫_ℝ = ⟪S u.val,S (v-cirClosedConstantMeanLift hν hr j false v)⟫_ℝ
  have h := cirClosedConstantMeanLift_light_pivot_orthogonal hν hr j u.val v u.prop
  change J u.val (cirClosedConstantMeanLift hν hr j false v) = 0 at h
  rw [hilbertPivotMass_apply] at h
  rw [map_sub,inner_sub_right,h,sub_zero]

/-- Embed the centered time graph into the full light time graph by
lifting its dual derivative through the centered test projection. -/
noncomputable def cirLightCenteredEvolutionGraphLift :
    cirCenteredZeroTraceEnergyGraph hν hr j T false →L[ℝ] zeroTraceTimeGraph (μ := μt) J 0 :=
  zeroTraceTimeGraphMap K J 0 p Q (cirLightCenteredMass_comp_subtype hν hr j)

/-- A full light form that annihilates factor-constant tests on centered
states gives the same evolution after the graph and source are lifted. -/
theorem cirLightCenteredEvolution_extendsToFull
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A μt)
    (C₀ C₁ : ℝ≥0) (hC₀ : ∀ᵐ t ∂μt, ‖A t‖ ≤ C₀)
    (hV : ∀ᵐ t ∂μt, ∀ (u : U) (v : V), A t u.val (cirClosedConstantMeanLift hν hr j false v) = 0)
    (g : cirCenteredZeroTraceEnergyGraph hν hr j T false) :
    let B (t : ℝ) := cirCenteredSpatialRestriction hν hr j false (A t)
    ∀ (hB : AEStronglyMeasurable B μt) (hC₁ : ∀ᵐ t ∂μt, ‖B t‖ ≤ C₁),
      zeroTraceEvolutionOperator J A hA C₀ hC₀ (cirLightCenteredEvolutionGraphLift hν hr j g) =
        (Q).compLpL 2 μt (cirCenteredEvolutionOperator hν hr j T false B hB C₁ hC₁ g) := by
  intro B hB hC₁
  have hAB : ∀ᵐ t ∂μt, (A t).comp p = (Q).comp (B t) := by
    filter_upwards [hV] with t ht
    ext u v : 2
    change A t u.val v = A t u.val (v-cirClosedConstantMeanLift hν hr j false v)
    rw [map_sub,ht u v,sub_zero]
  exact zeroTraceEvolutionOperator_comp_graphMap p Q J K (cirLightCenteredMass_comp_subtype hν hr j)
    A B hA hB C₀ C₁ hC₀ hC₁ hAB g

end Light

end DufetelleMath.MathematicalFinance
