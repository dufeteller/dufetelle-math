import DufetelleMath.MathematicalFinance.CIRLocalDensePivotPositivity
import DufetelleMath.MathematicalFinance.CIRPhysicalPivotDensity
import DufetelleMath.MathematicalFinance.CIRLocalClassInverse
import Foundations.Analysis.DensePivotWeakEvolution

/-! Positive bounded propagation in the stationary CIR pivot. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLocalPositivePivotGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalPositivePivotGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "X" => (Lp V 2 τ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "W" => (Lp B ⊤ τ : Type)
local notation "bb" => (boundedBochnerTimePath hT : C(Θ,B) → W)

/-- Continuously varying frozen local CIR coefficients give a bounded
positive initial-state propagation at either stationary weight. -/
theorem exists_cirLocalPositivePivotEvolution (a b c L σ q : C(Θ,B))
    {κ β : ℝ} (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hG : ∀ t (u : V), κ*‖u‖^2 ≤ cirLocalSpatialForm hν hr ξ j heavy (a t) (b t) (c t) (L t) (σ t) (q t) u u+
      β*‖S u‖^2) :
    let A := cirBochnerTranslatedSpatialForm hν hr ξ j heavy false (bb a) (bb b) (bb c) (bb L) (bb σ) (bb q) 0
    ∃ (R : H →L[ℝ] C(Θ,H)) (U : H →L[ℝ] X),
      ‖R‖ ≤ Real.sqrt (Real.exp ((2*β)*T)) ∧
      ‖U‖ ≤ Real.sqrt ((1+(2*β)*T*Real.exp ((2*β)*T))/κ) ∧
      (∀ p, R p ⟨0,left_mem_Icc.mpr hT⟩ = p) ∧
      (∀ p, (R p,U p) ∈ timeContinuousImageGraph hT S) ∧
      (∀ p : H, (∀ᵐ z ∂μe, 0 ≤ p z) → ∀ t : Θ, ∀ᵐ z ∂μe, 0 ≤ R p t z) ∧
      (∀ p u, initialPivotBochnerWeakEquation S A p u ↔ u = U p) := by
  intro A
  let p := projIcc 0 T hT
  let F (t : ℝ) := cirLocalSpatialForm hν hr ξ j heavy (a (p t)) (b (p t)) (c (p t)) (L (p t)) (σ (p t)) (q (p t))
  obtain ⟨E,hE,_⟩ := exists_cirLocalPhysicalClassEquiv_of_continuousCoefficients hν hr ξ j heavy
    hT a b c L σ q hκ hβ hG
  have hClass : A =ᵐ[τ] F := by
    filter_upwards [cirBochnerTranslatedSpatialForm_ae hν hr ξ j heavy false (bb a) (bb b) (bb c) (bb L) (bb σ) (bb q) 0,
      boundedBochnerTimePath_ae hT a,boundedBochnerTimePath_ae hT b,boundedBochnerTimePath_ae hT c,
      boundedBochnerTimePath_ae hT L,boundedBochnerTimePath_ae hT σ,boundedBochnerTimePath_ae hT q]
      with t ht ha hb hc hL hσ hq
    have hb' : A t = cirLocalSpatialForm hν hr ξ j heavy (bb a t) (bb b t) (bb c t) (bb L t) (bb σ t) (bb q t) := by
      simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,Bool.false_eq_true,ite_false] using ht
    change bb a t = a (p t) at ha
    change bb b t = b (p t) at hb
    change bb c t = c (p t) at hc
    change bb L t = L (p t) at hL
    change bb σ t = σ (p t) at hσ
    change bb q t = q (p t) at hq
    exact hb'.trans (by rw [ha,hb,hc,hL,hσ,hq])
  have hF : ∀ t (u : V), κ*‖u‖^2 ≤ F t u u+(2*β)/2*‖S u‖^2 := by
    intro t u
    rw [show (2*β)/2 = β by ring]
    exact hG (p t) u
  have hA : ∀ᵐ t ∂τ, ∀ u : V, κ*‖u‖^2 ≤ A t u u+(2*β)/2*‖S u‖^2 := by
    filter_upwards [hClass] with t ht u
    change A t = F t at ht
    exact ht.symm ▸ hF t u
  have hD := denseRange_cirClosedEnergyGraph_state hν hr j heavy
  have hβ₂ : 0 ≤ 2*β := by positivity
  have hE' : E.toContinuousLinearMap = zeroTraceEvolutionOfClass J A := hE
  obtain ⟨R,U,hR,hrBound,huBound,hrInit,hrep,hWeak⟩ :=
    exists_densePivotWeakEvolution hT hκ hβ₂ S hD A E hE' hA
  refine ⟨R,U,hrBound,huBound,hrInit,hrep,?_,hWeak⟩
  intro x hx t
  have hp := ae_nonneg_cirLocalDenseInitialPivotTrace hν hr hT ξ j heavy
    (a ∘ p) (b ∘ p) (c ∘ p) (L ∘ p) (σ ∘ p) (q ∘ p) hκ hβ₂ A hClass E hE' hD (ae_of_all _ hF) x hx t
  exact (congrArg (fun r : H →L[ℝ] C(Θ,H) => ∀ᵐ z ∂μe, 0 ≤ r x t z) hR).mpr hp

end DufetelleMath.MathematicalFinance
