/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSpatialFormContinuity
import DufetelleMath.MathematicalFinance.CIRStationarySpatialRestriction
import DufetelleMath.MathematicalFinance.CIRUncenteredTimeInverse
import Mathlib.Topology.ContinuousMap.Compact

/-! Inversion for the actual continuous CIR coefficient families. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCoefficientGraphNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCoefficientGraphNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirCoefficientBilinearNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

/-- Continuous bounded coefficient fields and the physical Gårding bound
give a bounded inverse of the centered CIR evolution on the actual graph. -/
theorem exists_cirCenteredEvolutionEquiv_of_continuousCoefficients {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (hT : 0 ≤ T) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c L σ q : C(Icc (0 : ℝ) T, Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)))
    {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hG : ∀ t (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)),
      cirClosedEnergyMarginal hν hr j heavy u = 0 →
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t) u u +
        β*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0 u‖^2) :
    let V := ↥(cirCenteredGraphSubmodule hν hr j heavy)
    let μ := volume.restrict (Ioc 0 T)
    let A : C(Icc (0 : ℝ) T, cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
        cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ] ℝ) :=
      ⟨fun t => cirLinearizedSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t),
        continuous_cirLinearizedSpatialForm hν hr j heavy ξ a D c L σ q
          a.continuous D.continuous c.continuous L.continuous σ.continuous q.continuous⟩
    let C : ℝ≥0 := ‖A‖₊
    let P (t : ℝ) := cirCenteredSpatialFamilyRestriction hν hr j heavy A (projIcc 0 T hT t)
    ∃ (hA : AEStronglyMeasurable P μ) (hC : ∀ᵐ t ∂μ, ‖P t‖ ≤ C)
      (E : cirCenteredZeroTraceEnergyGraph hν hr j T heavy ≃L[ℝ] Lp (V →L[ℝ] ℝ) 2 μ),
      E.toContinuousLinearMap = cirCenteredEvolutionOperator hν hr j T heavy P hA C hC ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp ((2*β)*T)/κ) (1+(C : ℝ)*Real.exp ((2*β)*T)/κ) * ‖F‖ := by
  intro V μ A C P
  have hC (t : Icc (0 : ℝ) T) : ‖A t‖ ≤ C := ContinuousMap.norm_coe_le_norm A t
  exact exists_cirCenteredEvolutionEquiv_of_spatialGarding hν hr j hT heavy A C hC hκ hβ hG

/-- Continuous bounded coefficients and the local physical Gårding bound
give the full CIR evolution after displacement of the rank-one terms. -/
theorem exists_cirLocalEvolutionEquiv_of_continuousCoefficients {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (hT : 0 ≤ T) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (a D c L σ q : C(Icc (0 : ℝ) T, Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy)))
    {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hG : ∀ t (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)),
      κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t) u u +
        β*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0 u‖^2) :
    let w := cirEnergyMeasure ν rate j heavy
    let V := ↥(cirClosedEnergyGraph ν rate w)
    let μ := volume.restrict (Ioc 0 T)
    let J := hilbertPivotMass (cirClosedEnergyGraph_component ν rate w 0)
    let A : C(Icc (0 : ℝ) T, V →L[ℝ] V →L[ℝ] ℝ) :=
      ⟨fun t => cirLocalSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t),
        continuous_cirLocalSpatialForm hν hr j heavy ξ a D c L σ q
          a.continuous D.continuous c.continuous L.continuous σ.continuous q.continuous⟩
    let C : ℝ≥0 := ‖A‖₊
    let P (t : ℝ) := A (projIcc 0 T hT t)
    ∃ (hA : AEStronglyMeasurable P μ) (hC : ∀ᵐ t ∂μ, ‖P t‖ ≤ C)
      (E : zeroTraceTimeGraph (μ := μ) J 0 ≃L[ℝ] Lp (V →L[ℝ] ℝ) 2 μ),
      E.toContinuousLinearMap = zeroTraceEvolutionOperator J P hA C hC ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp ((2*β)*T)/κ) (1+(C : ℝ)*Real.exp ((2*β)*T)/κ) * ‖F‖ := by
  intro w V μ J A C P
  have hC : ∀ᵐ t ∂μ, ‖P t‖ ≤ C := ae_of_all _ fun t => ContinuousMap.norm_coe_le_norm A _
  let _ : SecondCountableTopologyEither ℝ (V →L[ℝ] V →L[ℝ] ℝ) :=
    secondCountableTopologyEither_of_left ℝ _
  have hA : AEStronglyMeasurable P μ := (A.continuous.comp continuous_projIcc).aestronglyMeasurable
  refine ⟨hA,hC,?_⟩
  have hG' (t : Icc (0 : ℝ) T) (u : V) :
      κ*‖u‖^2 ≤ A t u u+(2*β)/2*‖cirClosedEnergyGraph_component ν rate w 0 u‖^2 := by
    rw [show (2*β)/2 = β by ring]
    exact hG t u
  exact exists_cirFullEvolutionEquiv_of_garding hν hr j hT heavy A hA C hC hκ (by positivity) hG'

end DufetelleMath.MathematicalFinance
