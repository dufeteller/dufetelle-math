/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMeasurablePivotAction

/-! Positive propagation for measurable frozen CIR forms. -/

open TopologicalSpace Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirActionPropagationGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirActionPropagationGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "U" => (Lp V 2 τ : Type)
local notation "P" => C(Icc (0 : ℝ) T,H)
local notation "D" => (U →L[ℝ] F)

local notation "Loc" => cirLocalSpatialForm hν hr ξ j heavy
local notation "Form[" a "," b "," c "," L "," σ "," q "]" =>
  fun t : ℝ => Loc (a t) (b t) (c t) (L t) (σ t) (q t)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j heavy

include hν hr in
/-- A single pair of operator families works for all coercive local
actions on the band. Analyticity is in the space-time action norm. -/
theorem exists_cirPositiveActionPropagation :
    ∃ (R : D → H →L[ℝ] P) (W : D → H →L[ℝ] U),
      ∀ (X : D) {κ k : ℝ}, IsCIRLocalPivotAction j heavy X κ k → 0 < κ → 0 ≤ k →
        IsPivotActionPropagation hT S X (R X) (W X) ∧
        AnalyticAt ℝ R X ∧ AnalyticAt ℝ W X ∧
        ∀ p : H, (∀ᵐ z ∂μe, 0 ≤ p z) → ∀ t : Icc (0 : ℝ) T,
          ∀ᵐ z ∂μe, 0 ≤ R X p t z := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μe) := inferInstance
  let _ : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μe))
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  have hi := cirClosedEnergyGraph_state_injective hν hr j heavy
  have hd := denseRange_cirClosedEnergyGraph_state hν hr j heavy
  have hprop := exists_analytic_pivotActionPropagation hT S hi hd
  refine hprop.elim fun R hR => hR.elim fun W hW => ⟨R,W,?_⟩
  intro X κ k hl hκ hk
  have hinv := isInvertible_pivotActionEvolution hT S hi X hκ hk
    (IsCIRLocalPivotAction.garding j heavy hl)
  have h := hW X hinv
  exact ⟨h.1,h.2.1,h.2.2,IsCIRLocalPivotAction.nonneg hν hr hT j heavy hl hκ.le hk h.1⟩

/-- Full energy and continuous pivot evolution from the scalar fields,
with positivity at every date for arbitrary nonnegative pivot data. -/
theorem exists_cirPositiveMeasurablePropagation
    (a b c L σ q : ℝ → B)
    (ha : Field a) (hb : Field b) (hc : Field c) (hL : Field L) (hσ : Field σ) (hq : Field q)
    {M : ℝ} (hB : ∀ᵐ t ∂τ, ‖(a t,b t,c t)‖ ≤ M ∧ ‖L t‖ ≤ M ∧ ‖σ t‖ ≤ M ∧ ‖q t‖ ≤ M)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ᵐ t ∂τ, ∀ v : V, κ*‖v‖^2 ≤
      Loc (a t) (b t) (c t) (L t) (σ t) (q t) v v + k/2*‖S v‖^2) :
    ∃ (X : D) (R : H →L[ℝ] P) (W : H →L[ℝ] U),
      RepresentsPivotAction X Form[a,b,c,L,σ,q] ∧
      IsPivotActionPropagation hT S X R W ∧
      ∀ p : H, (∀ᵐ z ∂μe, 0 ≤ p z) → ∀ t : Icc (0 : ℝ) T,
        ∀ᵐ z ∂μe, 0 ≤ R p t z := by
  have hx := exists_cirMeasurablePivotAction hν hr ξ j heavy a b c L σ q ha hb hc hL hσ hq hB
  refine hx.elim fun X hX => ?_
  have hl := isCIRLocalPivotAction_of_representation hν hr ξ j heavy a b c L σ q hX hG
  have hprop := exists_cirPositiveActionPropagation hν hr hT j heavy
  refine hprop.elim fun R hR => hR.elim fun W hW => ?_
  have h := hW X hl hκ hk
  exact ⟨X,R X,W X,hX,h.1,h.2.2.2⟩

end DufetelleMath.MathematicalFinance
