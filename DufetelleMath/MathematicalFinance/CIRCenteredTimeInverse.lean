/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredTimeEnergy
import Foundations.Analysis.FixedPivotGalerkinExistence

/-! Inversion of the actual centered CIR time graph under a uniform Gårding bound. -/

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 180000

namespace DufetelleMath.MathematicalFinance

private theorem cirCenteredGraphMass_diagonal {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirCenteredGraphSubmodule hν hr j heavy) :
    cirCenteredGraphMass hν hr j heavy u u = ‖cirCenteredGraphState hν hr j heavy u‖^2 :=
  (cirCenteredGraphMass_apply hν hr j heavy u u).trans (real_inner_self_eq_norm_sq _)

private theorem cirCenteredGraphMass_positive {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirCenteredGraphSubmodule hν hr j heavy) (hu : u ≠ 0) :
    0 < cirCenteredGraphMass hν hr j heavy u u := by
  have hs : cirCenteredGraphState hν hr j heavy u ≠ 0 := by
    intro hz
    apply hu
    apply Subtype.ext
    apply cirClosedEnergyGraph_state_injective hν hr j heavy
    exact hz.trans (map_zero _).symm
  exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hs)).trans_eq
    (cirCenteredGraphMass_diagonal hν hr j heavy u).symm

private theorem cirCenteredGraphMass_symmetric {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u v : cirCenteredGraphSubmodule hν hr j heavy) :
    cirCenteredGraphMass hν hr j heavy u v = cirCenteredGraphMass hν hr j heavy v u := by
  rw [cirCenteredGraphMass_apply, cirCenteredGraphMass_apply, real_inner_comm]

/-- For a continuous time family of centered forms, the Gårding bound yields
a unique evolution for each square-integrable dual source. The inverse
controls the physical state and its dual derivative in the closed graph. -/
theorem exists_cirCenteredEvolutionEquiv {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) {T : ℝ} (hT : 0 ≤ T) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (A : C(Icc (0 : ℝ) T, cirCenteredGraphSubmodule hν hr j heavy →L[ℝ]
      cirCenteredGraphSubmodule hν hr j heavy →L[ℝ] ℝ))
    (hA : AEStronglyMeasurable (fun t => A (projIcc 0 T hT t)) (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A (projIcc 0 T hT t)‖ ≤ C)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ t : Icc (0 : ℝ) T, ∀ u,
      κ*‖u‖^2 ≤ A t u u+k/2*‖cirCenteredGraphState hν hr j heavy u‖^2) :
    let V := ↥(cirCenteredGraphSubmodule hν hr j heavy)
    ∃ E : cirCenteredZeroTraceEnergyGraph hν hr j T heavy ≃L[ℝ]
          Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)),
      E.toContinuousLinearMap =
        cirCenteredEvolutionOperator hν hr j T heavy (fun t => A (projIcc 0 T hT t)) hA C hC ∧
      ∀ F, ‖E.symm F‖ ≤ max (Real.exp (k*T)/κ) (1+(C : ℝ)*Real.exp (k*T)/κ) * ‖F‖ := by
  intro V
  let μ := cirEnergyMeasure ν rate j heavy
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) := inferInstance
  let S : SeparableSpace V := inferInstanceAs (SeparableSpace (cirCenteredGraphSubmodule hν hr j heavy))
  let N : NormedAddCommGroup V := cirCenteredGraphNormedGroup hν hr j heavy
  let H : @InnerProductSpace ℝ V _ N.toSeminormedAddCommGroup := inferInstanceAs
    (InnerProductSpace ℝ (cirCenteredGraphSubmodule hν hr j heavy))
  let P : CompleteSpace V := cirCenteredGraphSubmodule_completeSpace hν hr j heavy
  let J := cirCenteredGraphMass hν hr j heavy
  have hG' (t : Icc (0 : ℝ) T) (u : V) : κ*‖u‖^2 ≤ A t u u+k/2*J u u := by
    have he := congrArg (fun z : ℝ => A t u u+k/2*z) (cirCenteredGraphMass_diagonal hν hr j heavy u)
    exact (hG t u).trans_eq he.symm
  exact @DufetelleMath.Analysis.exists_zeroTraceEvolutionEquiv_of_continuous_garding
    V N H P S T hT J (cirCenteredGraphMass_positive hν hr j heavy)
    (cirCenteredGraphMass_symmetric hν hr j heavy) A hA C hC κ k hκ hk hG'

end DufetelleMath.MathematicalFinance
