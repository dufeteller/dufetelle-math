/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredClassInverse
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-! The stationary centered Gårding inverse on bounded time coefficient classes. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCenteredOnlyInverseGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenteredOnlyInverseGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirCenteredOnlyInverseFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

theorem isInvertible_cirCenteredClass_of_garding (hT : 0 ≤ T)
    (a D c L σ q : C(Icc (0 : ℝ) T,B)) {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hG : ∀ t (u : V), cirClosedEnergyMarginal hν hr j heavy u = 0 →
      κ*‖u‖^2 ≤ cirLinearizedSpatialForm hν hr ξ j heavy (a t) (D t) (c t) (L t) (σ t) (q t) u u +
      β*‖cirClosedEnergyGraph_component ν rate μe 0 u‖^2) :
    let b := boundedBochnerTimePath hT
    let S := cirCenteredTranslatedBochnerForm hν hr ξ j heavy (b a) (b D) (b c) (b L) (b σ) (b q) 0
    (zeroTraceEvolutionOfClass J S).IsInvertible := by
  intro b S
  exact Exists.imp (fun _ h => And.left h) (exists_cirCenteredPhysicalClassEquiv_of_continuousCoefficients hν hr ξ j heavy hT a D c L σ q hκ hβ hG)

end DufetelleMath.MathematicalFinance
