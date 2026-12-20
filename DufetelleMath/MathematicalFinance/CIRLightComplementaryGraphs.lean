import DufetelleMath.MathematicalFinance.CIRLightMarginalMassMaps
import Foundations.Analysis.ComplementaryTimeGraphEquiv

/-! Simultaneous decomposition of the light time graph and the dual source space. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirComplementaryGraphsGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirComplementaryGraphsSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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
local notation "r₀" => cirLightMarginalSourceRestriction hν hr j
local notation "l₀" => cirLightMarginalSourceLift hν hr j
local notation "r₁" => cirCenteredFluxSourceRestriction hν hr j false
local notation "l₁" => cirLightCenteredSourceLift hν hr j
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Y₀" => (V₀ →L[ℝ] ℝ)
local notation "Y₁" => (V₁ →L[ℝ] ℝ)

noncomputable local instance cirComplementaryGraphsScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirComplementaryGraphsScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

private theorem scalar_section (u : V₀) : p₀ (i₀ u) = u :=
  DFunLike.congr_fun (cirConstantMarginalProjection_section hν hr j false) u

private theorem centered_section (u : V₁) : p₁ (i₁ u) = u := by
  apply Subtype.ext
  change u.val-P u.val = u.val
  rw [cirClosedConstantMeanLift_eq_zero hν hr j false _ u.property,sub_zero]

private theorem scalar_centered_zero (u : V₁) : p₀ (i₁ u) = 0 := by
  apply Subtype.ext
  exact cirClosedConstantMeanLift_eq_zero hν hr j false _ u.property

private theorem centered_scalar_zero (u : V₀) : p₁ (i₀ u) = 0 := by
  apply Subtype.ext
  change u.val-P u.val = 0
  rw [(mem_cirConstantMarginalGraph_iff hν hr j false _).mp u.property,sub_self]

private theorem scalar_dual_section (f : Y₀) : r₀ (l₀ f) = f := by
  ext u : 1
  exact congrArg f (scalar_section hν hr j u)

private theorem centered_dual_section (f : Y₁) : r₁ (l₁ f) = f := by
  ext u : 1
  exact congrArg f (centered_section hν hr j u)

private theorem scalar_centered_dual_zero (f : Y₁) : r₀ (l₁ f) = 0 := by
  ext u : 1
  change f (p₁ (i₀ u)) = 0
  rw [centered_scalar_zero,map_zero]

private theorem centered_scalar_dual_zero (f : Y₀) : r₁ (l₀ f) = 0 := by
  ext u : 1
  change f (p₀ (i₁ u)) = 0
  rw [scalar_centered_zero,map_zero]

/-- The light time graph decomposes into the scalar marginal time graph and
the actual original-gamma-centered time graph, both with zero trace. -/
noncomputable def cirLightTimeGraphScalarCenteredEquiv :
    zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ]
      zeroTraceTimeGraph (μ := τ) J₀ 0 × zeroTraceTimeGraph (μ := τ) J₁ 0 :=
  zeroTraceTimeGraph_complementarySectionEquiv J J₀ J₁ 0 p₀ i₀ p₁ i₁ r₀ l₀ r₁ l₁
    (cirLightMarginalMass_projection hν hr j) (cirLightCenteredMass_projection hν hr j)
    (cirLightMarginalMass_section hν hr j) (cirLightCenteredMass_comp_subtype hν hr j)
    (scalar_section hν hr j) (centered_section hν hr j)
    (scalar_dual_section hν hr j) (centered_dual_section hν hr j)
    (scalar_centered_zero hν hr j) (centered_scalar_zero hν hr j)
    (scalar_centered_dual_zero hν hr j) (centered_scalar_dual_zero hν hr j)
    (cirLightMarginalCentered_reconstruct hν hr j) (cirLightMarginalCenteredSource_reconstruct hν hr j)

/-- Splitting a time-dependent full load restricts it to the scalar and
centered test spaces almost everywhere. -/
noncomputable def cirLightSourceScalarCenteredEquiv : Lp Y 2 τ ≃L[ℝ] Lp Y₀ 2 τ × Lp Y₁ 2 τ :=
  complementarySectionEquivLp r₀ l₀ r₁ l₁ (scalar_dual_section hν hr j) (centered_dual_section hν hr j)
    (scalar_centered_dual_zero hν hr j) (centered_scalar_dual_zero hν hr j) (cirLightMarginalCenteredSource_reconstruct hν hr j)

end DufetelleMath.MathematicalFinance
