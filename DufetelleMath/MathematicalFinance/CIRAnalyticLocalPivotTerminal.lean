/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRAnalyticTranslatedBochnerForm
import Foundations.Analysis.BoundedBochnerTimePathCLM
import Foundations.Analysis.OpenGardingPivotPropagation
import DufetelleMath.MathematicalFinance.CIRPhysicalPivotDensity

/-! Analytic frozen CIR interval propagation from physical coefficient paths. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirAnalyticLocalPivotGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirAnalyticLocalPivotGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type)
local notation "C" => (Lp (V →L[ℝ] Y) ⊤ τ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "bb" => (boundedBochnerTimePath hT : C(Θ,B) → Lp B ⊤ τ)

/-- The stationary local form used for the homogeneous CIR pivot problem. -/
noncomputable def cirLocalBoundedFormOfPaths (a b c L σ q : C(Θ,B)) : C :=
  cirBochnerTranslatedSpatialForm hν hr ξ j heavy false (bb a) (bb b) (bb c) (bb L) (bb σ) (bb q) 0

/-- Analytic compact time paths of the six physical coefficients give an
analytic family of the actual frozen local form. -/
theorem analyticAt_cirLocalBoundedFormOfPaths {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a b c L σ q : D → C(Θ,B)} {d : D}
    (ha : AnalyticAt ℝ a d) (hb : AnalyticAt ℝ b d) (hc : AnalyticAt ℝ c d)
    (hL : AnalyticAt ℝ L d) (hσ : AnalyticAt ℝ σ d) (hq : AnalyticAt ℝ q d) :
    AnalyticAt ℝ (fun p => cirLocalBoundedFormOfPaths hν hr hT ξ j heavy (a p) (b p) (c p) (L p) (σ p) (q p)) d := by
  let E : C(Θ,B) →L[ℝ] Lp B ⊤ τ := boundedBochnerTimePathCLM hT
  have hmap (f : D → C(Θ,B)) (hf : AnalyticAt ℝ f d) : AnalyticAt ℝ (fun p => bb (f p)) d :=
    (E.analyticAt (f d)).comp hf
  exact analyticAt_cirBochnerTranslatedSpatialForm hν hr ξ j heavy false 0
    (hmap a ha) (hmap b hb) (hmap c hc) (hmap L hL) (hmap σ hσ) (hmap q hq)

/-- In a neighborhood of an invertible frozen physical CIR reference,
the interval propagator on the actual pivot is analytic. -/
theorem exists_analytic_cirLocalPivotTerminal {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a b c L σ q : D → C(Θ,B)} {d : D} {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (ha : AnalyticAt ℝ a d) (hb : AnalyticAt ℝ b d) (hc : AnalyticAt ℝ c d)
    (hL : AnalyticAt ℝ L d) (hσ : AnalyticAt ℝ σ d) (hq : AnalyticAt ℝ q d) :
    let A (p : D) := cirLocalBoundedFormOfPaths hν hr hT ξ j heavy (a p) (b p) (c p) (L p) (σ p) (q p)
    ∀ (E₀ : G ≃L[ℝ] F), E₀.toContinuousLinearMap = zeroTraceEvolutionOfClass J (A d) →
      (∀ᵐ t ∂τ, ∀ u, κ*‖u‖^2 ≤ A d t u u+k/2*‖S u‖^2) →
      let ev : C(Θ,H) →L[ℝ] H := ContinuousMap.evalCLM ℝ ⟨T,right_mem_Icc.mpr hT⟩
      ∃ (E : D → G ≃L[ℝ] F),
        (∀ᶠ p in 𝓝 d, (E p).toContinuousLinearMap = zeroTraceEvolutionOfClass J (A p) ∧
          ∀ᵐ t ∂τ, ∀ u, (κ/2)*‖u‖^2 ≤ A p t u u+k/2*‖S u‖^2) ∧
        AnalyticAt ℝ (fun p => ev.comp (denseInitialPivotTrace hT S (A p) (E p))) d := by
  intro A E₀ hE hG ev
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  have hA : AnalyticAt ℝ A d := analyticAt_cirLocalBoundedFormOfPaths hν hr hT ξ j heavy ha hb hc hL hσ hq
  exact exists_analytic_denseInitialPivotTerminal_of_reference hT hκ hk S
    (denseRange_cirClosedEnergyGraph_state hν hr j heavy) hA E₀ hE hG

end DufetelleMath.MathematicalFinance
