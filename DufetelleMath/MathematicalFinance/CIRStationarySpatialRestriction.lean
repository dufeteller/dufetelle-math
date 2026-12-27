/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredTimeInverse

/-! Restriction of the physical CIR spatial form to the centered graph. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance
noncomputable section

local instance cirUncenteredGraphNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

local instance cirUncenteredGraphNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

/-- Restrict both arguments of a physical spatial form to the closed
zero-marginal graph. This restriction preserves operator-norm continuity. -/
noncomputable def cirCenteredSpatialRestriction {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    let V := ↥(cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy))
    let Z := ↥(cirCenteredGraphSubmodule hν hr j heavy)
    (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] Z →L[ℝ] Z →L[ℝ] ℝ :=
  DufetelleMath.Analysis.restrictBilinearForm (cirCenteredGraphSubmodule hν hr j heavy).subtypeL

/-- The restricted form retains the ordinary physical current pairings on
centered jets. -/
@[simp]
theorem cirCenteredSpatialRestriction_apply {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (A : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ] ℝ)
    (u v : cirCenteredGraphSubmodule hν hr j heavy) :
    cirCenteredSpatialRestriction hν hr j heavy A u v = A u.val v.val := rfl

/-- A Gårding estimate stated using the physical spatial jet and its actual
gamma marginal is the Gårding estimate of the centered evolution form. -/
theorem cirCenteredSpatialRestriction_garding {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (A : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ] ℝ)
    (κ β : ℝ)
    (hG : ∀ u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy),
      cirClosedEnergyMarginal hν hr j heavy u = 0 →
      κ*‖u‖^2 ≤ A u u+β*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0 u‖^2)
    (u : cirCenteredGraphSubmodule hν hr j heavy) :
    κ*‖u‖^2 ≤ cirCenteredSpatialRestriction hν hr j heavy A u u +
      β*‖cirCenteredGraphState hν hr j heavy u‖^2 :=
  hG u.val u.property

/-- Restriction to the centered graph preserves a uniform operator norm
bound on the physical spatial form. -/
theorem cirCenteredSpatialRestriction_norm_le {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (A : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ] ℝ) :
    ‖cirCenteredSpatialRestriction hν hr j heavy A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg A)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (ContinuousLinearMap.opNorm_nonneg A) (norm_nonneg u))
  intro v
  rw [cirCenteredSpatialRestriction_apply]
  exact ((A u.val).le_opNorm v.val).trans
    (mul_le_mul_of_nonneg_right (A.le_opNorm u.val) (norm_nonneg v.val))

/-- Restrict a continuous time family of physical forms to the centered
spatial graph with its actual CIR norm. -/
noncomputable def cirCenteredSpatialFamilyRestriction {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (A : C(Icc (0 : ℝ) T, cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ] ℝ)) :
    C(Icc (0 : ℝ) T, cirCenteredGraphSubmodule hν hr j heavy →L[ℝ]
      cirCenteredGraphSubmodule hν hr j heavy →L[ℝ] ℝ) :=
  ⟨fun t => cirCenteredSpatialRestriction hν hr j heavy (A t),
    (cirCenteredSpatialRestriction hν hr j heavy).continuous.comp A.continuous⟩

/-- A continuous family of physical forms that satisfies the Gårding
inequality on zero-marginal states gives the bounded inverse of the
centered time equation with those physical currents. -/
theorem exists_cirCenteredEvolutionEquiv_of_spatialGarding {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (hT : 0 ≤ T) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (A : C(Icc (0 : ℝ) T, cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ] ℝ))
    (C : ℝ≥0) (hC : ∀ t, ‖A t‖ ≤ C) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hG : ∀ t (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)),
      cirClosedEnergyMarginal hν hr j heavy u = 0 →
      κ*‖u‖^2 ≤ A t u u+β*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0 u‖^2) :
    let V := ↥(cirCenteredGraphSubmodule hν hr j heavy)
    let μ := volume.restrict (Ioc 0 T)
    let a (t : ℝ) := cirCenteredSpatialFamilyRestriction hν hr j heavy A (projIcc 0 T hT t)
    ∃ (hA : AEStronglyMeasurable a μ) (hC' : ∀ᵐ t ∂μ, ‖a t‖ ≤ C)
      (E : cirCenteredZeroTraceEnergyGraph hν hr j T heavy ≃L[ℝ] Lp (V →L[ℝ] ℝ) 2 μ),
      E.toContinuousLinearMap = cirCenteredEvolutionOperator hν hr j T heavy a hA C hC' ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp ((2*β)*T)/κ) (1+(C : ℝ)*Real.exp ((2*β)*T)/κ) * ‖F‖ := by
  intro V μ a
  let B := cirCenteredSpatialFamilyRestriction hν hr j heavy A
  let _ : NormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ V (V →L[ℝ] ℝ)
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance
  have hA : AEStronglyMeasurable a μ := (B.continuous.comp continuous_projIcc).aestronglyMeasurable
  have hC' : ∀ᵐ t ∂μ, ‖a t‖ ≤ C := ae_of_all _ fun t =>
    (cirCenteredSpatialRestriction_norm_le hν hr j heavy (A (projIcc 0 T hT t))).trans
      (hC (projIcc 0 T hT t))
  have hG' (t : Icc (0 : ℝ) T) (u : V) :
      κ*‖u‖^2 ≤ B t u u+(2*β)/2*‖cirCenteredGraphState hν hr j heavy u‖^2 := by
    rw [show (2*β)/2 = β by ring]
    exact cirCenteredSpatialRestriction_garding hν hr j heavy (A t) κ β (hG t) u
  exact ⟨hA, hC', exists_cirCenteredEvolutionEquiv hν hr j hT heavy B hA C hC'
    hκ (by positivity) hG'⟩


end

end DufetelleMath.MathematicalFinance
