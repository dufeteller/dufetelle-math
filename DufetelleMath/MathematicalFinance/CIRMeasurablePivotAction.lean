/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedPivotAction
import DufetelleMath.MathematicalFinance.CIRMeasurableLocalForm
import DufetelleMath.MathematicalFinance.CIRUniformSpatialFormNorm
import DufetelleMath.MathematicalFinance.CIRLocalPivotAction

/-! Construct the action of measurable frozen CIR coefficients. -/

open TopologicalSpace Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirMeasurableActionGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMeasurableActionGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

/-- Measurability of the six scalar fields and the original uniform
coefficient bounds suffice. The coefficient paths need not take values
in a separable subspace of the essential supremum norm. -/
theorem exists_cirMeasurablePivotAction
    (a b c L σ q : ℝ → B)
    (ha : Field a) (hb : Field b) (hc : Field c) (hL : Field L) (hσ : Field σ) (hq : Field q)
    {M : ℝ} (hB : ∀ᵐ t ∂τ, ‖(a t,b t,c t)‖ ≤ M ∧ ‖L t‖ ≤ M ∧ ‖σ t‖ ≤ M ∧ ‖q t‖ ≤ M) :
    ∃ X : D, RepresentsPivotAction X Form[a,b,c,L,σ,q] := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μe) := inferInstance
  let _ : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μe))
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  let K := ‖cirSelectedHorizontalFluxCoefficientMap hν hr j heavy false‖
  let C := cirHardyMultiplierBudget ν rate false
  refine exists_pivotAction_of_measurable Form[a,b,c,L,σ,q]
    (measurable_cirLocalSpatialForm_apply hν hr ξ j heavy a b c L σ q ha hb hc hL hσ hq)
    (M := K*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M) ?_
  refine hB.mono fun t ht => ?_
  exact norm_cirSelectedSpatialForm_uniform_le hν hr ξ j heavy false (a t,b t,c t)
    (L t) (σ t) (q t) le_rfl ht.1 ht.2.1 ht.2.2.1 ht.2.2.2

theorem isCIRLocalPivotAction_of_representation {X : D}
    (a b c L σ q : ℝ → B)
    (hX : RepresentsPivotAction X Form[a,b,c,L,σ,q])
    {κ k : ℝ} (hG : ∀ᵐ t ∂τ, ∀ v : V, κ*‖v‖^2 ≤
      Loc (a t) (b t) (c t) (L t) (σ t) (q t) v v + k/2*‖S v‖^2) :
    IsCIRLocalPivotAction j heavy X κ k :=
  ⟨Form[a,b,c,L,σ,q],hX,hG,Eventually.of_forall fun t =>
    cirLocalSpatialForm_negativePart hν hr j heavy ξ (a t) (b t) (c t) (L t) (σ t) (q t)⟩

end DufetelleMath.MathematicalFinance
