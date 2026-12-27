/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeightedEnergyGraph
import Foundations.Analysis.FixedPivotEmbedding
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Evolution in the full spatial energy graph with the physical pivot. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance
noncomputable section

local instance cirFullSpatialGraphNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

local instance cirFullSpatialGraphNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

/-- The Gårding inverse on the full closed CIR energy graph uses its
actual density pivot. This is the space of the local equation with the
rank-one contribution in the source at the heavy weight. -/
theorem exists_cirFullEvolutionEquiv_of_garding {ν rate T : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (hT : 0 ≤ T) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (A : C(Icc (0 : ℝ) T, cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ]
      cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy) →L[ℝ] ℝ))
    (hA : AEStronglyMeasurable (fun t => A (projIcc 0 T hT t)) (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A (projIcc 0 T hT t)‖ ≤ C)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ t : Icc (0 : ℝ) T, ∀ u,
      κ*‖u‖^2 ≤ A t u u+k/2*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0 u‖^2) :
    let w := cirEnergyMeasure ν rate j heavy
    let μ := volume.restrict (Ioc 0 T)
    let V := ↥(cirClosedEnergyGraph ν rate w)
    let J := DufetelleMath.Analysis.hilbertPivotMass (cirClosedEnergyGraph_component ν rate w 0)
    ∃ E : DufetelleMath.Analysis.zeroTraceTimeGraph (μ := μ) J 0 ≃L[ℝ] Lp (V →L[ℝ] ℝ) 2 μ,
      E.toContinuousLinearMap =
        DufetelleMath.Analysis.zeroTraceEvolutionOperator J (fun t => A (projIcc 0 T hT t)) hA C hC ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp (k*T)/κ) (1+(C : ℝ)*Real.exp (k*T)/κ) * ‖F‖ := by
  intro w μ V J
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 w) := inferInstance
  let S : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate w))
  let N : NormedAddCommGroup V := (cirClosedEnergyGraph ν rate w).normedAddCommGroup
  let H : @InnerProductSpace ℝ V _ N.toSeminormedAddCommGroup :=
    inferInstanceAs (InnerProductSpace ℝ (cirClosedEnergyGraph ν rate w))
  let P : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate w
  exact @DufetelleMath.Analysis.exists_zeroTraceEvolutionEquiv_of_injectivePivot
    V (Lp ℝ 2 w) N H inferInstance inferInstance P S T hT
    (cirClosedEnergyGraph_component ν rate w 0) (cirClosedEnergyGraph_state_injective hν hr j heavy)
    A hA C hC κ k hκ hk hG

end

end DufetelleMath.MathematicalFinance
