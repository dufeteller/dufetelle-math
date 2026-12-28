/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCurrentFieldMap
import DufetelleMath.MathematicalFinance.CIRAnalyticLocalCurrent

/-! The two horizontal increments as an analytic time action. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] boundedFieldSeminormedRing boundedFieldRing boundedFieldAlgebra
  boundedFieldGroup boundedFieldSpace

variable {ν rate T₀ : ℝ} (j : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Θ" => Icc (0 : ℝ) T₀
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)
local notation "F" => (boundedMeasurableFields Ω : Type)
local notation "μ" => cirEnergyMeasure ν rate j false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Field" => HasCIRMeasurableField (ν := ν) (rate := rate) j false
local notation "V" => boundedFieldValue

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "J" => cirJointCurrentForm hν hr j

/-- A common parameter for the four coefficient fields gives a single
action. Neither the spatial bound nor its Gårding cost depends on the
selection of times. -/
theorem exists_cirAnalyticCurrentFields
    (θ : ℝ → Θ) (hθ : Measurable θ) (L : ℝ → B) (hL : Field L)
    {K : ℝ} (hK : 0 ≤ K) (hl : ∀ᵐ t ∂τ, ‖L t‖ ≤ K)
    (a b c d : E →L[ℝ] F)
    (ha : ∀ x, ‖a x‖ ≤ ‖x‖) (hb : ∀ x, ‖b x‖ ≤ ‖x‖)
    (hc : ∀ x, ‖c x‖ ≤ ‖x‖) (hd : ∀ x, ‖d x‖ ≤ ‖x‖)
    (g : D → E) {p : D} (hg : AnalyticAt ℝ g p) :
    ∃ A B₀ C G : ℝ → D → B,
      (∀ t y, ∀ᵐ z ∂μ, A t y z = V (a (g y)) (θ t,z) ∧ B₀ t y z = V (b (g y)) (θ t,z) ∧
        C t y z = V (c (g y)) (θ t,z) ∧ G t y z = V (d (g y)) (θ t,z)) ∧
      HasCIRAnalyticLocalCurrent (ν := ν) (rate := rate) (T := T) j
        (fun t y => J (A t y) (B₀ t y) (C t y) (G t y) (L t)) p
        (cirJointCurrentBudget ν rate K*1*‖g p‖) := by
  have lift := exists_cirCurrentFieldMap (ν := ν) (rate := rate) (E := E) j θ hθ
  obtain ⟨A,hA,hA₀,eA⟩ := lift a ha
  obtain ⟨B₀,hB,hB₀,eB⟩ := lift b hb
  obtain ⟨C,hC,hC₀,eC⟩ := lift c hc
  obtain ⟨G,hG,hG₀,eG⟩ := lift d hd
  refine ⟨fun t y => A t (g y),fun t y => B₀ t (g y),fun t y => C t (g y),fun t y => G t (g y),
    fun t y => (eA t (g y)).and ((eB t (g y)).and ((eC t (g y)).and (eG t (g y)))),?_⟩
  have h := exists_cirJointCurrentAction hν hr j A B₀ C G L hA hB hC hG hL hK zero_le_one hl
    (fun x => Eventually.of_forall fun t => by
      rw [one_mul]
      exact ⟨hA₀ t x,hB₀ t x,hC₀ t x,hG₀ t x⟩)
  exact HasCIRLinearCurrentAction.analytic j h hg
    (fun t v => cirJointCurrentForm_negativePart hν hr j _ _ _ _ _ v)

end DufetelleMath.MathematicalFinance
