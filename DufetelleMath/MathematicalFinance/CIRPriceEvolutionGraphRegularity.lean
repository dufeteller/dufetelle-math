import DufetelleMath.MathematicalFinance.CIRTimeGraphPriceDerivative
import Foundations.Analysis.EvolutionSpatialDifferenceBound

/-! First weak price derivative from bounds on the physical evolution. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPriceEvolutionGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPriceEvolutionGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirPriceEvolutionFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j heavy : Type)
local notation "Jc" => cirCenteredGraphMass hν hr j heavy
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "shift" => (fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy)
local notation "dual" => (fun d : ℝ => cirClosedEnergyGraph_priceShiftDual hν hr j d heavy)

/-- First-order source and spatial commutator defects give a price derivative
in the entire zero-trace physical evolution graph. -/
theorem exists_cirEvolutionZeroTracePriceDerivative
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A τ)
    (C : ℝ≥0) (hC : ∀ᵐ t ∂τ, ‖A t‖ ≤ C)
    (g : zeroTraceTimeGraph (μ := τ) J 0) {M K D : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hE : ∀ u, ‖u‖ ≤ M*‖zeroTraceEvolutionOperator J A hA C hC u‖)
    (hK' : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᵐ t ∂τ, ‖(A t).comp (shift d)-(dual d).comp (A t)‖ ≤ K*d)
    (hF : let F := zeroTraceEvolutionOperator J A hA C hC g
      ∀ᶠ d : ℝ in 𝓝[>] 0, ‖(dual d).compLpL 2 τ F-F‖ ≤ D*d) :
    ∃ G : zeroTraceTimeGraph (μ := τ) J 0, ‖G‖ ≤ M*(D+K*‖g.val.1‖) ∧ ∀ φ : cirInteriorTests,
      (cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ).compLpL 2 τ G.val.1 =
        (cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy φ).compLpL 2 τ g.val.1 := by
  refine exists_cirZeroTraceTimeGraph_priceDerivative hν hr j heavy g ?_
  filter_upwards [hK',hF,self_mem_nhdsWithin] with d hd hFd hp
  exact norm_zeroTraceEvolution_graph_difference_le J (shift d) (dual d)
    (hilbertPivotMass_comp_cirPriceShift hν hr j d heavy) A hA C hC g
    hM hK (show 0 ≤ d from le_of_lt hp) hE hd hFd

/-- The analogous derivative of the centered evolution remains centered
in both its mass pairing and its zero-trace time graph. -/
theorem exists_cirCenteredEvolutionZeroTracePriceDerivative
    (A : ℝ → Vc →L[ℝ] Vc →L[ℝ] ℝ) (hA : AEStronglyMeasurable A τ)
    (C : ℝ≥0) (hC : ∀ᵐ t ∂τ, ‖A t‖ ≤ C)
    (g : zeroTraceTimeGraph (μ := τ) Jc 0) {M K D : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hE : ∀ u, ‖u‖ ≤ M*‖zeroTraceEvolutionOperator Jc A hA C hC u‖)
    (hK' : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᵐ t ∂τ,
      ‖(A t).comp (cirCenteredGraph_priceShift hν hr j d heavy)-
        (cirCenteredGraph_priceShiftDual hν hr j heavy d).comp (A t)‖ ≤ K*d)
    (hF : let F := zeroTraceEvolutionOperator Jc A hA C hC g
      ∀ᶠ d : ℝ in 𝓝[>] 0, ‖(cirCenteredGraph_priceShiftDual hν hr j heavy d).compLpL 2 τ F-F‖ ≤ D*d) :
    let I := (cirCenteredGraphSubmodule hν hr j heavy).subtypeL
    ∃ G : zeroTraceTimeGraph (μ := τ) Jc 0, ‖G‖ ≤ M*(D+K*‖g.val.1‖) ∧ ∀ φ : cirInteriorTests,
      ((cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ).comp I).compLpL 2 τ G.val.1 =
        ((cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy φ).comp I).compLpL 2 τ g.val.1 := by
  intro I
  refine exists_cirCenteredZeroTraceTimeGraph_priceDerivative hν hr j heavy g ?_
  filter_upwards [hK',hF,self_mem_nhdsWithin] with d hd hFd hp
  exact norm_zeroTraceEvolution_graph_difference_le Jc (cirCenteredGraph_priceShift hν hr j d heavy)
    (cirCenteredGraph_priceShiftDual hν hr j heavy d) (cirCenteredGraphMass_comp_cirPriceShift hν hr j heavy d)
    A hA C hC g hM hK (show 0 ≤ d from le_of_lt hp) hE hd hFd

end

end DufetelleMath.MathematicalFinance
