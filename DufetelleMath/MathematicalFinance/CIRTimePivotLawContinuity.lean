import Foundations.Analysis.DensityPivotLawContinuity
import DufetelleMath.MathematicalFinance.CIRTimePivotProbability

/-! Weak continuity of the probability law from the stationary continuous CIR pivot. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPivotLawGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPivotLawGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "γ" => gammaMeasure ν rate
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)

/-- A nonnegative centered stationary pivot gives a probability path with fixed
price marginal and continuous expectations for every square-integrable payoff
of the reference product probability. -/
theorem exists_cirCenteredTimePivot_continuousLaw (hT : 0 ≤ T) (g : G)
    (hcenter : ∀ᵐ t ∂τ, cirClosedEnergyMarginal hν hr j heavy (g.val.1 t) = 0)
    (hpos : ∀ t : Θ, ∀ᵐ z ∂μe, 0 ≤ 1+zeroTracePivotTrace hT S g t z)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] {C : ℝ≥0∞} (hC : C ≠ ⊤) (hQ : Q ≤ C • w) :
    ∃ ρ : Θ → Measure (ℝ × ℝ), (∀ t, (ρ t).map Prod.fst = Q ∧ IsProbabilityMeasure (ρ t)) ∧
      (∀ t, ∃ r : ℝ × ℝ → ℝ, Measurable r ∧ r =ᵐ[μe] zeroTracePivotTrace hT S g t ∧
        ρ t = (Q.prod γ).withDensity (fun z => ENNReal.ofReal (1+r z))) ∧
      (∀ f : ℝ × ℝ → ℝ, MemLp f 2 (Q.prod γ) → Continuous (fun t => ∫ z, f z ∂ρ t)) := by
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let μ := Q.prod γ
  have hμ : μ ≤ C • μe := calc
    μ ≤ (C • w).prod γ := Measure.prod_mono hQ le_rfl
    _ = C • (Measure.prod w γ) := Measure.prod_smul_left C
    _ ≤ C • μe := by
      have h := cirLightMeasure_le hν hr j heavy
      gcongr
  have hDom := Measure.absolutelyContinuous_of_le_smul hμ
  let p := zeroTracePivotTrace hT S g
  let hp := exists_cirCenteredTimePivot_probability hν hr j heavy hT g hcenter hpos (fun _ => Q)
    (fun _ => Measure.absolutelyContinuous_of_le_smul hQ)
  let r (t : Θ) := (hp t).choose
  let ρ (t : Θ) := μ.withDensity (fun z => ENNReal.ofReal (1+r t z))
  have hMeas (t : Θ) : Measurable (r t) := (hp t).choose_spec.1
  have hRep (t : Θ) : r t =ᵐ[μe] p t := (hp t).choose_spec.2.1
  have hPositive (t : Θ) : ∀ᵐ z ∂μ, 0 ≤ 1+r t z := by
    apply hDom.ae_le
    filter_upwards [hpos t,hRep t] with z hz he
    exact hz.trans_eq (congrArg (fun a : ℝ => 1+a) he.symm)
  refine ⟨ρ,fun t => (hp t).choose_spec.2.2,fun t => ⟨r t,hMeas t,hRep t,rfl⟩,?_⟩
  intro f hf
  exact continuous_integral_of_relativeDensityPivot hC hμ p ρ
    (fun t => ⟨r t,hMeas t,hRep t,hPositive t,rfl⟩) hf

end DufetelleMath.MathematicalFinance
