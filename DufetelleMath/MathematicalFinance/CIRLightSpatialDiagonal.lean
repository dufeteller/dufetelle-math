import DufetelleMath.MathematicalFinance.CIRLightMarginalMassMaps
import DufetelleMath.MathematicalFinance.CIRMarginalFormProjection
import DufetelleMath.MathematicalFinance.CIRCenteredFormConstantTest

/-! The two spatial diagonal identities for the full light CIR form. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLightSpatialDiagonalGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLightSpatialDiagonalSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "K₀" => cirConstantMarginalGraph hν hr j false
local notation "K₁" => cirCenteredGraphSubmodule hν hr j false
local notation "V₀" => (K₀ : Type)
local notation "V₁" => (K₁ : Type)
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "J₀" => cirScalarMarginalMass hν hr j
local notation "J₁" => cirCenteredGraphMass hν hr j false
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Y₀" => (V₀ →L[ℝ] ℝ)
local notation "Y₁" => (V₁ →L[ℝ] ℝ)
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "W" => (Lp (Lp ℝ ⊤ μe) ⊤ τ : Type)
local notation "p₀" => cirConstantMarginalProjection hν hr j false
local notation "r₀" => cirLightMarginalSourceRestriction hν hr j
local notation "i₁" => (K₁).subtypeL
local notation "l₁" => cirLightCenteredSourceLift hν hr j
local notation "P" => cirClosedConstantMeanLift hν hr j false
local notation "S₀" => (cirClosedEnergyMarginal hν hr j false).comp (K₀).subtypeL
local notation "D₀" => (cirClosedEnergyMarginalDerivative hν hr j false).comp (K₀).subtypeL

noncomputable local instance cirLightSpatialDiagonalScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirLightSpatialDiagonalScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

noncomputable local instance cirLightSpatialDiagonalScalarFormGroup : NormedAddCommGroup (V₀ →L[ℝ] Y₀) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- The scalar spatial form is the physical restriction of the full CIR
form along factor-constant tests and the projection of the trial state. -/
theorem cirFullLightSpatialForm_marginal (a b c L q : Lp ℝ ⊤ μe) (a₀ b₀ c₀ L₀ q₀ : B₀)
    (ha : a =ᵐ[μe] fun z => a₀ z.1) (hb : b =ᵐ[μe] fun z => b₀ z.1)
    (hc : c =ᵐ[μe] fun z => c₀ z.1) (hL : L =ᵐ[μe] fun z => L₀ z.1)
    (hq : q =ᵐ[μe] fun z => q₀ z.1) :
    (r₀).comp (cirFullLinearizedSpatialForm hν hr j ξ a b c L q) =
      (weightedScalarPriceForm S₀ D₀ ((1/2 : ℝ) • a₀) b₀
        (bochnerScalarMul L₀ ((1/2 : ℝ) • a₀)) (bochnerScalarMul L₀ b₀+q₀)).comp p₀ := by
  ext u v : 2
  exact cirFullLinearizedSpatialForm_project_marginal hν hr j ξ a b c L q a₀ b₀ c₀ L₀ q₀ ha hb hc hL hq u v

/-- The full form on the centered trial space agrees with the centered
operator extended by the centered test projection. -/
theorem cirFullLightSpatialForm_centered (a b c L q : Lp ℝ ⊤ μe) (a₀ b₀ c₀ L₀ q₀ : ℝ → ℝ)
    (ha : a =ᵐ[μe] fun z => a₀ z.1) (hb : b =ᵐ[μe] fun z => b₀ z.1)
    (hc : c =ᵐ[μe] fun z => c₀ z.1) (hL : L =ᵐ[μe] fun z => L₀ z.1)
    (hq : q =ᵐ[μe] fun z => q₀ z.1) :
    (l₁).comp (cirCenteredSpatialRestriction hν hr j false (cirLinearizedSpatialForm hν hr ξ j false a b c L 0 q)) =
      (cirFullLinearizedSpatialForm hν hr j ξ a b c L q).comp i₁ := by
  let A := cirLinearizedSpatialForm hν hr ξ j false a b c L 0 q
  ext u v : 2
  have hz : A u.val (P v) = 0 := cirLinearizedSpatialForm_light_constantTest_zero hν hr ξ j
    a b c L q a₀ b₀ c₀ L₀ q₀ ha hb hc hL hq u.val v u.property
  change A u.val (v-P v) = cirFullLinearizedSpatialForm hν hr j ξ a b c L q u.val v
  rw [map_sub,hz,sub_zero,cirFullLinearizedSpatialForm_on_centered hν hr j ξ a b c L q u.val u.property]

end DufetelleMath.MathematicalFinance
