/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCurrentVariations
import Foundations.Analysis.LinearPivotFamily

/-! Bounded linear lifting of a measurable variation to the light time pivot. -/

open TopologicalSpace Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Dual" => (V →L[ℝ] ℝ)
local notation "Form" => (V →L[ℝ] Dual)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "J" => cirJointCurrentForm hν hr j
local notation "Y" => cirPerturbedVerticalEnergyForm hν hr j false
local notation "W" => (B × B × B)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "U" => (Lp V 2 τ : Type)
local notation "F" => (Lp Dual 2 τ : Type)
local notation "Act" => (U →L[ℝ] F)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j false
local notation "Coeff" => (ℝ → E →L[ℝ] B)
local notation "CJ" => cirJointCurrentVariation hν hr j
local notation "CY" => cirPerturbedVerticalVariation hν hr j

/-- An action family has the prescribed slices and the same coefficient
bound on the whole time interval. -/
def HasCIRLinearCurrentAction (A : ℝ → E → Form) (C : ℝ) : Prop :=
  (∀ x, ∀ᵐ t ∂τ, ‖A t x‖ ≤ C*‖x‖) ∧
  ∃ X : E →L[ℝ] Act, ∀ x, ‖X x‖ ≤ C*‖x‖ ∧
    RepresentsPivotAction (X x) (fun t => A t x)

theorem hasCIRLinearCurrentAction (A : ℝ → E → Form) (G : ℝ → E →L[ℝ] Form)
    (he : ∀ t x, G t x = A t x)
    (hm : ∀ x u v, Measurable (fun t => A t x u v)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ∀ᵐ t ∂τ, ‖A t x‖ ≤ C*‖x‖) :
    HasCIRLinearCurrentAction (ν := ν) (rate := rate) (T := T) j A C := by
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let _ : SecondCountableTopology (Lp (EuclideanSpace ℝ (Fin 3)) 2 μ) := inferInstance
  let _ : SeparableSpace V := inferInstanceAs (SeparableSpace (cirClosedEnergyGraph ν rate μ))
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μ
  have eq : A = fun t x => G t x := funext fun t => funext fun x => (he t x).symm
  subst A
  refine ⟨hb,?_⟩
  exact exists_linear_pivotAction G hm hC hb

end DufetelleMath.MathematicalFinance
