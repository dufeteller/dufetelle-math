/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRClosedPrincipalEnergy
import Foundations.Analysis.ZeroTraceEvolutionOperator

/-! The zero-trace Bochner energy space for the physical centered CIR state. -/

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.MathematicalFinance
noncomputable section

local instance cirSpatialGraphNormedGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

local instance cirSpatialGraphNormedSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

/-- The actual closed physical subspace of spatial jets whose original
gamma marginal vanishes. -/
noncomputable abbrev cirCenteredGraphSubmodule {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    Submodule ℝ (cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :=
  (cirClosedEnergyMarginal hν hr j heavy).ker

noncomputable instance cirCenteredGraphNormedGroup {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    NormedAddCommGroup ↥(cirCenteredGraphSubmodule hν hr j heavy) :=
  (cirCenteredGraphSubmodule hν hr j heavy).normedAddCommGroup

noncomputable instance cirCenteredGraphNormedSpace {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    NormedSpace ℝ ↥(cirCenteredGraphSubmodule hν hr j heavy) :=
  (cirCenteredGraphSubmodule hν hr j heavy).normedSpace

/-- The centered subspace is complete in the physical graph norm. -/
instance cirCenteredGraphSubmodule_completeSpace {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    CompleteSpace (cirCenteredGraphSubmodule hν hr j heavy) :=
  (cirClosedEnergyMarginal hν hr j heavy).isClosed_ker.completeSpace_coe

/-- The state as a map from the centered physical graph to the actual
square-integrable pivot. -/
noncomputable def cirCenteredGraphState {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    cirCenteredGraphSubmodule hν hr j heavy →L[ℝ] Lp ℝ 2 (cirEnergyMeasure ν rate j heavy) :=
  (cirClosedEnergyGraph_component ν rate _ 0).comp (cirCenteredGraphSubmodule hν hr j heavy).subtypeL

/-- The pivot mass form on the centered spatial energy. -/
noncomputable def cirCenteredGraphMass {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    let V := ↥(cirCenteredGraphSubmodule hν hr j heavy)
    V →L[ℝ] V →L[ℝ] ℝ :=
  let V := ↥(cirCenteredGraphSubmodule hν hr j heavy)
  let H := ↥(Lp ℝ 2 (cirEnergyMeasure ν rate j heavy))
  let S := cirCenteredGraphState hν hr j heavy
  let I : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  (((ContinuousLinearMap.compL ℝ V H ℝ).flip S).comp I).comp S

@[simp]
theorem cirCenteredGraphMass_apply {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u v : cirCenteredGraphSubmodule hν hr j heavy) :
    cirCenteredGraphMass hν hr j heavy u v =
      ⟪cirCenteredGraphState hν hr j heavy u, cirCenteredGraphState hν hr j heavy v⟫_ℝ := rfl

/-- The pivot pairing embeds the centered energy injectively into its dual. -/
theorem cirCenteredGraphMass_injective {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    Function.Injective (cirCenteredGraphMass hν hr j heavy) := by
  let J := cirCenteredGraphMass hν hr j heavy
  intro u v he
  have hz : J (u-v) = 0 := by rw [map_sub, he, sub_self]
  have hq : J (u-v) (u-v) = 0 := DFunLike.congr_fun hz _
  change cirCenteredGraphMass hν hr j heavy (u-v) (u-v) = 0 at hq
  rw [cirCenteredGraphMass_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hq
  have hzero : cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j heavy) 0
      (u-v : cirCenteredGraphSubmodule hν hr j heavy).val = 0 := hq
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply cirClosedEnergyGraph_state_injective hν hr j heavy
  exact hzero.trans (map_zero _).symm

/-- The closed zero-trace CIR evolution graph consists of the square-integrable
centered energy state and its square-integrable dual time derivative. -/
noncomputable def cirCenteredZeroTraceEnergyGraph {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j T : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    let V := ↥(cirCenteredGraphSubmodule hν hr j heavy)
    let μ := volume.restrict (Ioc 0 T)
    Submodule ℝ (Lp V 2 μ × Lp (V →L[ℝ] ℝ) 2 μ) :=
  DufetelleMath.Analysis.zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T))
    (cirCenteredGraphMass hν hr j heavy) 0

/-- The graph is a Banach space with the value and dual derivative norm. -/
theorem completeSpace_cirCenteredZeroTraceEnergyGraph {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j T : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    CompleteSpace (cirCenteredZeroTraceEnergyGraph hν hr j T heavy) :=
  DufetelleMath.Analysis.completeSpace_zeroTraceTimeGraph _ _

/-- The equation on the centered time graph is the derivative plus the
bounded, measurable family of spatial variational operators. -/
noncomputable def cirCenteredEvolutionOperator {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j T : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (A : ℝ → cirCenteredGraphSubmodule hν hr j heavy →L[ℝ]
      cirCenteredGraphSubmodule hν hr j heavy →L[ℝ] ℝ)
    (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C) :
    cirCenteredZeroTraceEnergyGraph hν hr j T heavy →L[ℝ]
      Lp (cirCenteredGraphSubmodule hν hr j heavy →L[ℝ] ℝ) 2 (volume.restrict (Ioc 0 T)) :=
  DufetelleMath.Analysis.zeroTraceEvolutionOperator (cirCenteredGraphMass hν hr j heavy) A hA C hC

/-- A uniform stationary Gårding budget gives a bound for both the state
and weak time derivative in terms of the dual source. -/
theorem cirCenteredEvolutionOperator_graph_le {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j T : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (A : ℝ → cirCenteredGraphSubmodule hν hr j heavy →L[ℝ]
      cirCenteredGraphSubmodule hν hr j heavy →L[ℝ] ℝ)
    (hA : AEStronglyMeasurable A (volume.restrict (Ioc 0 T)))
    (C : ℝ≥0) (hC : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ‖A t‖ ≤ C)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ u,
      κ * ‖u‖^2 ≤ A t u u + k/2 * ‖cirCenteredGraphState hν hr j heavy u‖^2)
    (U : cirCenteredZeroTraceEnergyGraph hν hr j T heavy) :
    ‖U‖ ≤ max (Real.exp (k*T)/κ) (1+(C : ℝ)*Real.exp (k*T)/κ) *
      ‖cirCenteredEvolutionOperator hν hr j T heavy A hA C hC U‖ := by
  let J := cirCenteredGraphMass hν hr j heavy
  have hSymm (x y) : J x y = J y x := by
    change cirCenteredGraphMass hν hr j heavy x y = cirCenteredGraphMass hν hr j heavy y x
    rw [cirCenteredGraphMass_apply, cirCenteredGraphMass_apply, real_inner_comm]
  have hPos (x) : 0 ≤ J x x := by
    change 0 ≤ cirCenteredGraphMass hν hr j heavy x x
    rw [cirCenteredGraphMass_apply, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hG' : ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ u, κ*‖u‖^2 ≤ A t u u+k/2*J u u := by
    filter_upwards [hG] with t ht
    intro u
    change _ ≤ _ + k/2*cirCenteredGraphMass hν hr j heavy u u
    rw [cirCenteredGraphMass_apply, real_inner_self_eq_norm_sq]
    exact ht u
  exact DufetelleMath.Analysis.norm_zeroTraceEvolutionOperator_graph_le
    J hSymm hPos A hA C hC hκ hk hG' U

end

end DufetelleMath.MathematicalFinance
