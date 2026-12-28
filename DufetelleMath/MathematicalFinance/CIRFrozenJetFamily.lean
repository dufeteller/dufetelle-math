/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenTripleVariation
import DufetelleMath.MathematicalFinance.CIRFrozenRelativeGarding

/-! Measurable frozen triples with time-uniform control by scalar jets. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

local notation "Z" => (ℝ × ℝ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Values of the two increments and the price derivative of the first.
The linear maps are only required at fixed times. -/
def IsCIRFrozenJetData (μ : Measure Z) (w d p : E → ℝ × Z → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧
  (∀ x, Measurable (w x) ∧ Measurable (d x) ∧ Measurable (p x)) ∧
  (∀ x r, |w x r| ≤ C*‖x‖ ∧ |d x r| ≤ C*‖x‖ ∧ |p x r| ≤ C*‖x‖) ∧
  ∀ t : ℝ, ∃ A D P : E →L[ℝ] Lp ℝ ⊤ μ, ∀ x, ∀ᵐ z ∂μ,
    A x z = w x (t,z) ∧ D x z = d x (t,z) ∧ P x z = p x (t,z)

variable {ν rate : ℝ} (j : ℝ) (heavy : Bool)
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (B × B × B)
local notation "Meas" => HasCIRMeasurableTriple (ν := ν) (rate := rate) j heavy
local notation "At[" f "," x "," t "]" => (fun z : Z => f x (t,z))

theorem IsCIRFrozenJetData.envelope {w d p : E → ℝ × Z → ℝ} {C : ℝ}
    (h : IsCIRFrozenJetData μe w d p C) (x : E) (t : ℝ) {ε : ℝ} (he : C*‖x‖ ≤ ε) :
    ∀ᵐ z ∂μe, |1+w x (t,z)-1| ≤ 5*ε ∧ |d x (t,z)| ≤ 7*ε ∧ |1+p x (t,z)-1| ≤ 5*ε := by
  have hn := (mul_nonneg h.1 (norm_nonneg x)).trans he
  have h5 : ε ≤ 5*ε := by linarith
  have h7 : ε ≤ 7*ε := by linarith
  refine Eventually.of_forall fun z => ?_
  have hz := h.2.2.1 x (t,z)
  rw [add_sub_cancel_left,add_sub_cancel_left]
  exact ⟨hz.1.trans (he.trans h5),hz.2.1.trans (he.trans h7),hz.2.2.trans (he.trans h5)⟩

theorem exists_cirFrozenTripleFamily (b : ℝ → W) (hm : Meas b)
    {w d p : E → ℝ × Z → ℝ} {C : ℝ} (h : IsCIRFrozenJetData μe w d p C) :
    ∃ J : ℝ → E →L[ℝ] W,
      (∀ x, Meas (fun t => b t + J t x)) ∧
      (∀ x t, IsCIRFrozenTriple (b t) (b t + J t x) At[w,x,t] At[d,x,t] At[p,x,t]) ∧
      ∀ (x : E) (t : ℝ) {M : ℝ}, 0 ≤ M → ‖b t‖ ≤ M →
        ‖J t x‖ ≤ M*(5*C+7*C/2)*‖x‖ := by
  choose A D P hmaps using h.2.2.2
  let J := fun t => cirFrozenTripleVariation (b t) (A t) (D t) (P t)
  have hf (x : E) (t : ℝ) : IsCIRFrozenTriple (b t) (b t + J t x) At[w,x,t] At[d,x,t] At[p,x,t] :=
    isCIRFrozenTriple_of_maps (b t) (A t) (D t) (P t) x _ _ _ (hmaps t x)
  refine ⟨J,?_,hf,?_⟩
  · intro x
    have hx := h.2.1 x
    exact HasCIRMeasurableTriple.freeze j heavy hm (w x) (d x) (p x) hx.1 hx.2.1 hx.2.2 (hf x)
  intro x t M hM hb
  have hn := mul_nonneg h.1 (norm_nonneg x)
  have he := norm_cirFrozenRelativeCoefficient_sub_le j heavy (b t) (b t + J t x)
    hM hn hn hb (fun z => 1+w x (t,z)) At[d,x,t] (fun z => 1+p x (t,z))
    (IsCIRFrozenJetData.envelope j heavy h x t le_rfl) (hf x t)
  rw [add_sub_cancel_left] at he
  exact he.trans_eq (by ring)

end DufetelleMath.MathematicalFinance
