/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceEvolutionCoefficientClass
import Foundations.Analysis.FixedPivotGalerkinExistence

/-! Lift the continuous Gårding inverse to bounded form classes. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1650000

namespace DufetelleMath.Analysis

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [SeparableSpace X] {T : ℝ}

noncomputable local instance boundedFormClassGardingGroup : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (X →L[ℝ] ℝ)
local notation "S" => ↥(Lp (X →L[ℝ] Y) ⊤ τ)

/-- The norm-controlled Gårding inverse for a continuous representative
acts as an inverse of its bounded Bochner class, with the same bound. -/
theorem exists_zeroTraceEvolutionClassEquiv_of_continuous_garding
    (hT : 0 ≤ T) (J : X →L[ℝ] Y)
    (hJ : ∀ u, u ≠ 0 → 0 < J u u) (hSym : ∀ u v, J u v = J v u)
    (A : C(Icc (0 : ℝ) T, X →L[ℝ] Y)) (a : S)
    (he : a =ᵐ[τ] fun t => A (projIcc 0 T hT t)) {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ t u, κ*‖u‖^2 ≤ A t u u+k/2*J u u) :
    ∃ E : zeroTraceTimeGraph (μ := τ) J 0 ≃L[ℝ] Lp Y 2 τ,
      E.toContinuousLinearMap = zeroTraceEvolutionOfClass J a ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp (k*T)/κ) (1+‖A‖*Real.exp (k*T)/κ)*‖F‖ := by
  let P (t : ℝ) := A (projIcc 0 T hT t)
  let _ : SecondCountableTopologyEither ℝ (X →L[ℝ] Y) := secondCountableTopologyEither_of_left ℝ _
  have hP : AEStronglyMeasurable P τ := (A.continuous.comp continuous_projIcc).aestronglyMeasurable
  have hC : ∀ᵐ t ∂τ, ‖P t‖ ≤ ‖A‖₊ := ae_of_all _ fun _ => ContinuousMap.norm_coe_le_norm A _
  obtain ⟨E,hE,hbound⟩ :=
    exists_zeroTraceEvolutionEquiv_of_continuous_garding hT J hJ hSym A hP ‖A‖₊ hC hκ hk hG
  have hClass := zeroTraceEvolutionOfClass_eq J a P hP ‖A‖₊ hC he
  exact ⟨E,hE.trans hClass.symm,hbound⟩

end DufetelleMath.Analysis
