/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFrozenJetAction

/-! Positive analytic propagation of the frozen relative fields. -/

open TopologicalSpace Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirJetPropagationGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirJetPropagationGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

local notation "W" => (B × B × B)
local notation "Flux" => cirLocalHorizontalFluxCoefficientMap hν hr j heavy
local notation "K" => cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy Flux
local notation "A[" b "," L "," σ "," q "]" =>
  (fun t : ℝ => Loc (b t).1 (b t).2.1 (b t).2.2 (L t) (σ t) (q t))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Z" => (ℝ × ℝ)
local notation "At[" f "," x "," t "]" => (fun z : Z => f x (t,z))

local notation "Ref" => HasCIRFrozenReference (T := T) hν hr ξ j heavy
local notation "Rep" => RepresentsCIRFrozenAction (T := T) hν hr ξ j heavy

variable {M N κ k : ℝ} {w d p : E → ℝ × Z → ℝ} {C : ℝ}

/-- The same action represents the exact relative fields for all inputs.
On the prescribed ball it has a positive evolution, analytic in both
the continuous pivot and time-energy operator norms. -/
theorem exists_cirFrozenJetPropagation
    {b : ℝ → W} {L σ q : ℝ → B} (h : Ref b L σ q M N κ k)
    (hf : IsCIRFrozenJetData μe w d p C) {ε : ℝ} (hsmall : K M*(M*(5*ε+7*ε/2)) ≤ κ/2) :
    ∃ (X : E → D) (R : E → H →L[ℝ] P) (Y₀ : E → H →L[ℝ] U),
      ∀ x, Rep b L σ q (w x) (d x) (p x) (X x) ∧ AnalyticAt ℝ X x ∧
        (C*‖x‖ ≤ ε →
          IsCIRLocalPivotAction j heavy (X x) (κ/2) k ∧
          IsPivotActionPropagation hT S (X x) (R x) (Y₀ x) ∧
          AnalyticAt ℝ R x ∧ AnalyticAt ℝ Y₀ x ∧
          ∀ v : H, (∀ᵐ z ∂μe, 0 ≤ v z) → ∀ t : Icc (0 : ℝ) T,
            ∀ᵐ z ∂μe, 0 ≤ R x v t z) := by
  have h₀ := h.2.2.2.2
  have hκ : 0 < κ/2 := half_pos h₀.2.1
  have hk : 0 ≤ k := h₀.2.2.1
  have ha := exists_cirFrozenJetAction hν hr ξ j heavy h hf
  refine ha.elim fun X hX => ?_
  have hp := exists_cirPositiveActionPropagation hν hr hT j heavy
  refine hp.elim fun R hR => hR.elim fun Y₀ hY => ?_
  refine ⟨X,R ∘ X,Y₀ ∘ X,fun x => ⟨hX.1 x,hX.2.2 x,fun hx => ?_⟩⟩
  have hl := RepresentsCIRFrozenAction.local_of_small hν hr ξ j heavy h hf (hX.1 x) hx hsmall
  have he := hY (X x) hl hκ hk
  exact ⟨hl,he.1,he.2.1.comp (hX.2.2 x),he.2.2.1.comp (hX.2.2 x),he.2.2.2⟩

end DufetelleMath.MathematicalFinance
