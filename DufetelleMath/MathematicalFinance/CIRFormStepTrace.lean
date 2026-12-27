/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFormStep
import Foundations.Analysis.PivotShiftTrace
import DufetelleMath.MathematicalFinance.CIRPhysicalJetTypes

/-! Continuity and shifted initial data for interval operators prescribed by a form. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable (ν rate : ℝ) {T s t : ℝ}
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μe" => cirEnergyMeasure ν rate 0 false
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "U[" t "]" => (Lp V 2 τ[t] : Type)
local notation "B[" t "]" => (U[t] →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))
local notation "Trace[" t "]" => C(Icc (0 : ℝ) t,H)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Op" => (H →L[ℝ] H)
local notation "G" => cirPhysicalJetTimeGraph ν rate 0 T false
local notation "Step" => IsCIRFormStep ν rate 0

/-- Each terminal operator agrees with the trace of the evolution on the
longest interval, including both endpoints. -/
theorem cirFormStep_trace {P : ℝ → Y → Prop} {Z : ℝ → Op}
    (hP : ∀ t A B, P t A → P t B → A = B)
    (h : ∀ b, s ≤ b → b ≤ t → Step P s b (Z b))
    (hst : s ≤ t) {L : B[t-s]} {A : ℝ → Y}
    {R : H →L[ℝ] Trace[t-s]} {X : H →L[ℝ] U[t-s]}
    (hrx : IsPivotActionPropagation (sub_nonneg.mpr hst) S L R X)
    (ha : RepresentsPivotAction L A) (hf : ∀ x, P (s+x) (A x))
    (v : H) (u : Icc (0 : ℝ) (t-s)) : Z (s+u.val) v = R v u := by
  have hb : s+u.val ≤ t := (add_le_add_right u.prop.2 s).trans_eq (add_sub_cancel s t)
  have he := h _ (le_add_of_nonneg_right u.prop.1) hb
  refine he.elim fun h₀ hL => hL.elim fun L' hA => hA.elim fun A' ha' => ?_
  have eq := hrx.initial_terminal ha'.1 ha ha'.2.1 (show s+u.val-s ≤ t-s by linarith only [hb])
    (ae_of_all _ fun x => hP _ _ _ (ha'.2.2 x) (hf x)) v
  exact eq.trans (congrArg (R v) (Subtype.ext (show s+u.val-s = u.val by ring)))

theorem continuousOn_cirFormSteps {P : ℝ → Y → Prop} {Z : ℝ → Op}
    (hP : ∀ t A B, P t A → P t B → A = B)
    (h : ∀ b, s ≤ b → b ≤ t → Step P s b (Z b))
    (hst : s ≤ t) (v : H) :
    ContinuousOn (fun u => Z (s+u) v) (Icc 0 (t-s)) := by
  have he := h t hst le_rfl
  refine he.elim fun _ hL => hL.elim fun L hA => hA.elim fun A ha =>
    ha.1.elim fun R hX => hX.elim fun X hx => ?_
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  have hh : (Icc (0 : ℝ) (t-s)).domRestrict (fun u => Z (s+u) v) = ⇑(R v) :=
    funext (cirFormStep_trace ν rate hP h hst hx.1 ha.2.1 ha.2.2 v)
  rw [hh]
  exact (R v).continuous

/-- Remove the time translation from an interval starting at zero. -/
theorem IsCIRFormStep.initial {P : ℝ → Y → Prop} {Z : Op}
    (h : Step P 0 T Z) (hT : 0 ≤ T) :
    ∃ (L : B[T]) (A : ℝ → Y), IsPivotActionTerminal hT S L Z ∧
      RepresentsPivotAction L A ∧ ∀ x, P x (A x) := by
  let Good (s : ℝ) := ∃ (hs : 0 ≤ s) (L : B[s]) (A : ℝ → Y),
    IsPivotActionTerminal hs S L Z ∧ RepresentsPivotAction L A ∧ ∀ x, P x (A x)
  have he : Good (T-0) := by
    refine h.elim fun ht hL => hL.elim fun L hA => hA.elim fun A ha =>
      ⟨sub_nonneg.mpr ht,L,A,ha.1,ha.2.1,fun x => ?_⟩
    simpa only [zero_add] using ha.2.2 x
  rw [sub_zero] at he
  exact he.choose_spec

/-- A zero-trace correction evolving from a fixed graph vector determines
the same continuous trace as the terminal operators at every date. -/
theorem cirFormStep_shiftedTrace (hT : 0 ≤ T) {P : ℝ → Y → Prop} {Z : ℝ → Op}
    (hP : ∀ t A B, P t A → P t B → A = B)
    (h : ∀ t, 0 ≤ t → Step P 0 t (Z t)) (v : V) (x : G)
    (he : ∀ᵐ t ∂τ[T], ∀ A : Y, P t A → x.val.2 t + A (v+x.val.1 t) = 0)
    (t : Θ) : Z t.val (S v) = S v + (zeroTraceTimeEnergyEmbedding hT S x).val.1 t := by
  have hh := IsCIRFormStep.initial ν rate (h T hT) hT
  refine hh.elim fun L hA => hA.elim fun A ha => ha.1.elim fun R hX => hX.elim fun X hx => ?_
  have hi := IsCIRFormStep.initial ν rate (h t.val t.prop.1) t.prop.1
  refine hi.elim fun L' hA' => hA'.elim fun A' ha' => ?_
  have eq := hx.1.initial_terminal ha'.1 ha.2.1 ha'.2.1 t.prop.2
    (ae_of_all _ fun u => hP _ _ _ (ha'.2.2 u) (ha.2.2 u)) (S v)
  exact eq.trans (hx.1.shiftedTrace ha.2.1 v x (he.mono fun u hu => hu _ (ha.2.2 u)) t)

/-- It suffices to realize the total-state equation with one admissible
form at almost every date. No measurable choice of these witnesses is needed. -/
theorem cirFormStep_totalTrace (hT : 0 ≤ T) {P : ℝ → Y → Prop} {Z : ℝ → Op}
    (hP : ∀ t A B, P t A → P t B → A = B)
    (h : ∀ t, 0 ≤ t → Step P 0 t (Z t)) (v : V) (x : G)
    (he : ∀ᵐ t ∂τ[T], ∃ A : Y, P t A ∧ x.val.2 t + A (v+x.val.1 t) = 0)
    (t : Θ) : Z t.val (S v) = S v + (zeroTraceTimeEnergyEmbedding hT S x).val.1 t := by
  refine cirFormStep_shiftedTrace ν rate hT hP h v x ?_ t
  refine he.mono fun u hu A hA => ?_
  obtain ⟨B,hB,hx⟩ := hu
  rw [hP u A B hA hB]
  exact hx

end DufetelleMath.MathematicalFinance
