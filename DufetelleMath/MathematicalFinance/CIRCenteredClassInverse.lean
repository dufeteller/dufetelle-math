/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredTranslatedClasses
import Foundations.Analysis.BoundedBochnerTimePath
import DufetelleMath.MathematicalFinance.CIRContinuousCoefficientEvolution

/-! The stationary centered Gårding inverse on bounded time coefficient classes. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCenteredInverseClassGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenteredInverseClassGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirCenteredInverseClassFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "J" => cirCenteredGraphMass hν hr j heavy
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j heavy : Type)

/-- The Gårding inverse for continuous centered physical coefficients inverts
exactly the base form of the bounded-class translation orbit. -/
theorem exists_cirCenteredPhysicalClassEquiv_of_continuousCoefficients (hT : 0 ≤ T)
    (a D c L σ q : C(Icc (0 : ℝ) T,B)) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hG : ∀ t (u : V), cirClosedEnergyMarginal hν hr j heavy u = 0 →
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t) u u +
      β*‖cirClosedEnergyGraph_component ν rate μe 0 u‖^2) :
    let A : C(Icc (0 : ℝ) T,V →L[ℝ] V →L[ℝ] ℝ) :=
      ⟨fun t => cirLinearizedSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t),
        continuous_cirLinearizedSpatialForm hν hr j heavy ξ a D c L σ q
          a.continuous D.continuous c.continuous L.continuous σ.continuous q.continuous⟩
    let b := boundedBochnerTimePath hT
    let S := cirCenteredTranslatedBochnerForm hν hr ξ j heavy (b a) (b D) (b c) (b L) (b σ) (b q) 0
    ∃ E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Lp (Vc →L[ℝ] ℝ) 2 τ,
      E.toContinuousLinearMap = zeroTraceEvolutionOfClass J S ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp ((2*β)*T)/κ) (1+‖A‖*Real.exp ((2*β)*T)/κ) * ‖F‖ := by
  intro A b S
  let P (t : ℝ) := cirCenteredSpatialFamilyRestriction hν hr j heavy A (projIcc 0 T hT t)
  have he : S =ᵐ[τ] P := by
    filter_upwards [cirCenteredTranslatedBochnerForm_zero_ae hν hr ξ j heavy (b a) (b D) (b c) (b L) (b σ) (b q),
      boundedBochnerTimePath_ae hT a,boundedBochnerTimePath_ae hT D,boundedBochnerTimePath_ae hT c,
      boundedBochnerTimePath_ae hT L,boundedBochnerTimePath_ae hT σ,boundedBochnerTimePath_ae hT q]
      with t hS ha hD hc hL hσ hq
    have hb : S t = cirCenteredSpatialRestriction hν hr j heavy
        (cirLinearizedSpatialForm hν hr ξ j heavy (b a t) (b D t) (b c t) (b L t) (b σ t) (b q t)) := hS
    change b a t = _ at ha
    change b D t = _ at hD
    change b c t = _ at hc
    change b L t = _ at hL
    change b σ t = _ at hσ
    change b q t = _ at hq
    let p := projIcc 0 T hT t
    change S t = cirCenteredSpatialRestriction hν hr j heavy
      (cirLinearizedSpatialForm hν hr ξ j heavy (a p) (D p) (c p) (L p) (σ p) (q p))
    have he : cirLinearizedSpatialForm hν hr ξ j heavy (b a t) (b D t) (b c t) (b L t) (b σ t) (b q t) =
        cirLinearizedSpatialForm hν hr ξ j heavy (a p) (D p) (c p) (L p) (σ p) (q p) := by
      rw [ha,hD,hc,hL,hσ,hq]
    exact hb.trans (congrArg (cirCenteredSpatialRestriction hν hr j heavy) he)
  have hex := exists_cirCenteredEvolutionEquiv_of_continuousCoefficients hν hr ξ j hT heavy a D c L σ q hκ hβ hG
  obtain ⟨hP,hC,E,hE,hbound⟩ := hex
  have hClass := zeroTraceEvolutionOfClass_eq J S P hP ‖A‖₊ hC he
  exact ⟨E,hE.trans hClass.symm,hbound⟩

end DufetelleMath.MathematicalFinance
