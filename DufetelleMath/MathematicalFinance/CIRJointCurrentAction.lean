/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinearCurrentAction
import DufetelleMath.MathematicalFinance.CIRMeasurableJointForm

/-! Measurable time slices for the two additional action families. -/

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

/-- The extra horizontal and mixed terms define a bounded linear action
on time paths. The norm is controlled on each common time interval. -/
theorem exists_cirJointCurrentAction (a b c d : Coeff) (L : ℝ → B)
    (ha : ∀ x, Field (fun t => a t x)) (hb : ∀ x, Field (fun t => b t x))
    (hc : ∀ x, Field (fun t => c t x)) (hd : ∀ x, Field (fun t => d t x)) (hL : Field L)
    {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M) (hl : ∀ᵐ t ∂τ, ‖L t‖ ≤ K)
    (hn : ∀ x, ∀ᵐ t ∂τ, ‖a t x‖ ≤ M*‖x‖ ∧ ‖b t x‖ ≤ M*‖x‖ ∧
      ‖c t x‖ ≤ M*‖x‖ ∧ ‖d t x‖ ≤ M*‖x‖) :
    HasCIRLinearCurrentAction (ν := ν) (rate := rate) (T := T) j
      (fun t x => J (a t x) (b t x) (c t x) (d t x) (L t))
      (cirJointCurrentBudget ν rate K*M) := by
  let G := fun t => CJ (a t) (b t) (c t) (d t) (L t)
  refine hasCIRLinearCurrentAction j _ G
    (fun t x => cirJointCurrentVariation_apply hν hr j (a t) (b t) (c t) (d t) (L t) x)
    ?_ (mul_nonneg (cirJointCurrentBudget_nonneg ν rate hK) hM) ?_
  · intro x
    exact measurable_cirJointCurrentForm hν hr j _ _ _ _ _ (ha x) (hb x) (hc x) (hd x) hL
  intro x
  refine ((hn x).and hl).mono fun t ht => ?_
  refine le_trans ?_ (mul_assoc (cirJointCurrentBudget ν rate K) M ‖x‖).symm.le
  exact norm_cirJointCurrentForm_le hν hr j (a t x) (b t x) (c t x) (d t x) (L t)
    ht.1.1 ht.1.2.1 ht.1.2.2.1 ht.1.2.2.2 ht.2

end DufetelleMath.MathematicalFinance
