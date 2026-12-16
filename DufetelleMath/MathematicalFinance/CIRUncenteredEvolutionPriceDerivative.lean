import DufetelleMath.MathematicalFinance.CIRBochnerPriceDerivative
import DufetelleMath.MathematicalFinance.CIRPriceAdjointGraph
import Foundations.Analysis.EvolutionSpatialDifferenceBound

/-! First weak price derivative from bounds on the physical evolution. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPriceRegularityGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPriceRegularityGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirPriceRegularityFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μe 0)
local notation "shift" => (fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d heavy)
local notation "dual" => (fun d : ℝ => cirClosedEnergyGraph_priceShiftDual hν hr j d heavy)

/-- The uncentered physical evolution has a weak price derivative in
its Bochner graph when the spatial commutator and source defects are first order. -/
theorem exists_cirEvolutionBochnerPriceDerivative
    (A : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (hA : AEStronglyMeasurable A τ)
    (C : ℝ≥0) (hC : ∀ᵐ t ∂τ, ‖A t‖ ≤ C)
    (g : zeroTraceTimeGraph (μ := τ) J 0) {M K D : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hE : ∀ u, ‖u‖ ≤ M*‖zeroTraceEvolutionOperator J A hA C hC u‖)
    (hK' : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᵐ t ∂τ, ‖(A t).comp (shift d)-(dual d).comp (A t)‖ ≤ K*d)
    (hF : let F := zeroTraceEvolutionOperator J A hA C hC g
      ∀ᶠ d : ℝ in 𝓝[>] 0, ‖(dual d).compLpL 2 τ F-F‖ ≤ D*d) :
    ∃ v : Lp V 2 τ, ‖v‖ ≤ M*(D+K*‖g.val.1‖) ∧ ∀ φ : cirInteriorTests,
      (cirPriceValueTest (lt_trans zero_lt_one hν) hr j heavy φ).compLpL 2 τ v =
        (cirPriceWeakDerivativeTest (lt_trans zero_lt_one hν) hr j heavy φ).compLpL 2 τ g.val.1 := by
  refine exists_cirBochnerPriceDerivative_of_differenceBound (lt_trans zero_lt_one hν) hr j heavy
    g.val.1 (M*(D+K*‖g.val.1‖)) ?_
  filter_upwards [hK',hF,self_mem_nhdsWithin] with d hd hFd hp
  exact norm_zeroTraceEvolution_value_difference_le J (shift d) (dual d)
    (hilbertPivotMass_comp_cirPriceShift hν hr j d heavy) A hA C hC g
    hM hK (show 0 ≤ d from le_of_lt hp) hE hd hFd

end

end DufetelleMath.MathematicalFinance
