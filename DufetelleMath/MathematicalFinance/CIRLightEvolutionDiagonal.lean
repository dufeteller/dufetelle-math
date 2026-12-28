/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLightMarginalMassMaps
import DufetelleMath.MathematicalFinance.CIRMarginalFormProjection
import DufetelleMath.MathematicalFinance.CIRFullLinearizedBochnerForm
import Foundations.Analysis.ZeroTraceEvolutionIntertwining
import DufetelleMath.MathematicalFinance.CIRCenteredTranslatedClasses

/-! The two diagonal equation identities for the actual light CIR time operator. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLightEvolutionDiagonalGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLightEvolutionDiagonalSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

noncomputable local instance cirLightEvolutionDiagonalScalarGroup : NormedAddCommGroup V₀ :=
  (K₀).normedAddCommGroup

noncomputable local instance cirLightEvolutionDiagonalScalarSpace : NormedSpace ℝ V₀ :=
  (K₀).normedSpace

noncomputable local instance cirLightEvolutionDiagonalScalarFormGroup : NormedAddCommGroup (V₀ →L[ℝ] Y₀) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- The full Bochner time operator of the stationary light CIR linearization. -/
noncomputable def cirFullLightEvolution (a b c L q : W) : G →L[ℝ] Lp Y 2 τ :=
  zeroTraceEvolutionOfClass J (cirFullLinearizedBochnerSpatialForm hν hr ξ j a b c L q)

/-- The scalar equation is the marginal projection of the full equation
when the five spatial coefficients are lifted from price fields. -/
theorem cirFullLightEvolution_marginal (a b c L q : W) (a₀ b₀ c₀ L₀ q₀ : ℝ → B₀)
    (ha : ∀ᵐ t ∂τ, a t =ᵐ[μe] fun z => a₀ t z.1)
    (hb : ∀ᵐ t ∂τ, b t =ᵐ[μe] fun z => b₀ t z.1)
    (hc : ∀ᵐ t ∂τ, c t =ᵐ[μe] fun z => c₀ t z.1)
    (hL : ∀ᵐ t ∂τ, L t =ᵐ[μe] fun z => L₀ t z.1)
    (hq : ∀ᵐ t ∂τ, q t =ᵐ[μe] fun z => q₀ t z.1)
    (A₀ : Lp (V₀ →L[ℝ] Y₀) ⊤ τ)
    (hA₀ : A₀ =ᵐ[τ] fun t => weightedScalarPriceForm S₀ D₀ ((1/2 : ℝ) • a₀ t) (b₀ t)
      (bochnerScalarMul (L₀ t) ((1/2 : ℝ) • a₀ t)) (bochnerScalarMul (L₀ t) (b₀ t)+q₀ t)) :
    ((r₀).compLpL 2 τ).comp (cirFullLightEvolution hν hr ξ j a b c L q) =
      (zeroTraceEvolutionOfClass J₀ A₀).comp
        (zeroTraceTimeGraphMap J J₀ 0 p₀ r₀ (cirLightMarginalMass_projection hν hr j)) := by
  let Ae := cirFullLinearizedBochnerSpatialForm hν hr ξ j a b c L q
  have hform : ∀ᵐ t ∂τ, (r₀).comp (Ae t) = (A₀ t).comp p₀ := by
    filter_upwards [cirFullLinearizedBochnerSpatialForm_ae hν hr ξ j a b c L q,ha,hb,hc,hL,hq,hA₀]
      with t ht htA htB htC htL htQ ht₀
    change Ae t = _ at ht
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change Ae t u v.val = A₀ t (p₀ u) v
    calc
      _ = cirFullLinearizedSpatialForm hν hr j ξ (a t) (b t) (c t) (L t) (q t) u v.val :=
        congrArg (fun F : V →L[ℝ] Y => F u v.val) ht
      _ = weightedScalarPriceForm S₀ D₀ ((1/2 : ℝ) • a₀ t) (b₀ t)
          (bochnerScalarMul (L₀ t) ((1/2 : ℝ) • a₀ t)) (bochnerScalarMul (L₀ t) (b₀ t)+q₀ t) (p₀ u) v :=
        cirFullLinearizedSpatialForm_project_marginal hν hr j ξ (a t) (b t) (c t) (L t) (q t)
          (a₀ t) (b₀ t) (c₀ t) (L₀ t) (q₀ t) htA htB htC htL htQ u v
      _ = _ := congrArg (fun F : V₀ →L[ℝ] Y₀ => F (p₀ u) v) ht₀.symm
  exact zeroTraceEvolutionOfClass_intertwines J J₀ p₀ r₀ (cirLightMarginalMass_projection hν hr j) Ae A₀ hform

/-- On centered states the full form has the exact centered equation
when tested against both components of the full test space. -/
theorem cirFullLightEvolution_centered (a b c L q : W) (a₀ b₀ c₀ L₀ q₀ : ℝ → ℝ → ℝ)
    (ha : ∀ᵐ t ∂τ, a t =ᵐ[μe] fun z => a₀ t z.1)
    (hb : ∀ᵐ t ∂τ, b t =ᵐ[μe] fun z => b₀ t z.1)
    (hc : ∀ᵐ t ∂τ, c t =ᵐ[μe] fun z => c₀ t z.1)
    (hL : ∀ᵐ t ∂τ, L t =ᵐ[μe] fun z => L₀ t z.1)
    (hq : ∀ᵐ t ∂τ, q t =ᵐ[μe] fun z => q₀ t z.1) :
    (cirFullLightEvolution hν hr ξ j a b c L q).comp (cirLightCenteredEvolutionGraphLift hν hr j) =
      ((l₁).compLpL 2 τ).comp
        (zeroTraceEvolutionOfClass J₁ (cirCenteredTranslatedBochnerForm hν hr ξ j false a b c L 0 q 0)) := by
  let Ae := cirFullLinearizedBochnerSpatialForm hν hr ξ j a b c L q
  let A₁ := cirCenteredTranslatedBochnerForm hν hr ξ j false a b c L 0 q 0
  have hform : ∀ᵐ t ∂τ, (l₁).comp (A₁ t) = (Ae t).comp i₁ := by
    filter_upwards [cirFullLinearizedBochnerSpatialForm_ae hν hr ξ j a b c L q,
      cirCenteredTranslatedBochnerForm_zero_ae hν hr ξ j false a b c L 0 q,
      Lp.coeFn_zero (Lp ℝ ⊤ μe) ⊤ τ,ha,hb,hc,hL,hq] with t ht ht₁ hσ htA htB htC htL htQ
    let At := cirLinearizedSpatialForm hν hr ξ j false (a t) (b t) (c t) (L t) 0 (q t)
    have he : A₁ t = cirCenteredSpatialRestriction hν hr j false At := by
      change (0 : W) t = 0 at hσ
      simpa only [hσ,At] using ht₁
    change Ae t = _ at ht
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    change A₁ t u (cirClosedConstantCenter hν hr j false v) = Ae t u.val v
    have hz : At u.val (P v) = 0 := cirLinearizedSpatialForm_light_constantTest_zero hν hr ξ j
      (a t) (b t) (c t) (L t) (q t) (a₀ t) (b₀ t) (c₀ t) (L₀ t) (q₀ t) htA htB htC htL htQ u.val v u.property
    calc
      _ = At u.val (v-P v) := congrArg (fun F : V₁ →L[ℝ] Y₁ => F u (cirClosedConstantCenter hν hr j false v)) he
      _ = At u.val v := by rw [map_sub,hz,sub_zero]
      _ = cirFullLinearizedSpatialForm hν hr j ξ (a t) (b t) (c t) (L t) (q t) u.val v :=
        congrArg (fun F : Y => F v) (cirFullLinearizedSpatialForm_on_centered hν hr j ξ _ _ _ _ _ _ u.property).symm
      _ = _ := congrArg (fun F : V →L[ℝ] Y => F u.val v) ht.symm
  exact (zeroTraceEvolutionOfClass_intertwines J₁ J i₁ l₁ (cirLightCenteredMass_comp_subtype hν hr j) A₁ Ae hform).symm

end DufetelleMath.MathematicalFinance
