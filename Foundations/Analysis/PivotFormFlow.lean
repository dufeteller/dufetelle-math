/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedPivotAction
import Foundations.Analysis.AnalyticPivotAction
import Foundations.Analysis.PivotTerminalComposition

/-! All translated intervals of a bounded weakly measurable Gårding form. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

open TopologicalSpace
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (S : V →L[ℝ] H)
local notation "τ[" t "]" => volume.restrict (Ioc (0:ℝ) t)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "B[" t "]" => ((Lp V 2 τ[t] : Type _) →L[ℝ] (Lp Y 2 τ[t] : Type _))
local notation "Op" => (H →L[ℝ] H)

variable (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)

/-- The terminal operator is represented by the restriction of the
same time-dependent form, translated to the start of the interval. -/
def IsPivotFormStep (s t : ℝ) (Z : Op) : Prop :=
  ∃ (h : 0 ≤ t-s) (L : B[t-s]),
    RepresentsPivotAction L (fun u => a (s+u)) ∧ IsPivotActionTerminal h S L Z

def IsPivotFormFlow (F : ℝ → ℝ → Op) : Prop :=
  ∀ s t, s ≤ t → IsPivotFormStep S a s t (F s t)

theorem IsPivotFormFlow.diagonal {F : ℝ → ℝ → Op} (h : IsPivotFormFlow S a F) (s : ℝ) :
    F s s = ContinuousLinearMap.id ℝ H := by
  obtain ⟨_,_,_,hz⟩ := h s s le_rfl
  exact hz.zero (sub_self s)

theorem IsPivotFormFlow.compose {F : ℝ → ℝ → Op} (h : IsPivotFormFlow S a F)
    {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) : (F t u).comp (F s t) = F s u := by
  obtain ⟨_,_,ha,hz⟩ := h s u (hst.trans htu)
  obtain ⟨_,_,ha₁,hz₁⟩ := h s t hst
  obtain ⟨_,_,ha₂,hz₂⟩ := h t u htu
  refine hz.compose hz₁ hz₂ ha ha₁ ha₂ (by ring) (ae_of_all _ fun _ => rfl) ?_
  exact ae_of_all _ fun r => congrArg a (show t+r = s+(t-s+r) by ring)

/-- One choice of terminal operators on all intervals, with no strong
operator measurability hypothesis on the family of spatial forms. -/
theorem exists_pivotFormFlow [CompleteSpace V] [CompleteSpace H] [SeparableSpace V]
    (hS : Function.Injective S) (hd : DenseRange S)
    (ha : ∀ v w, Measurable (fun t => a t v w))
    {M κ k : ℝ} (hb : ∀ t, ‖a t‖ ≤ M) (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ t v, κ * ‖v‖^2 ≤ a t v v + k/2 * ‖S v‖^2) :
    ∃ F : ℝ → ℝ → Op, IsPivotFormFlow S a F := by
  have hex (s t : ℝ) : ∃ Z : Op, s ≤ t → IsPivotFormStep S a s t Z := by
    by_cases h : s ≤ t
    · have hT := sub_nonneg.mpr h
      obtain ⟨L,hL⟩ := exists_pivotAction_of_measurable (T:=t-s) (fun u => a (s+u))
        (fun v w => (ha v w).comp (measurable_const.add measurable_id))
        (ae_of_all _ fun _ => hb _)
      have hi := isInvertible_pivotActionEvolution hT S hS L hκ hk
        (hL.garding S (ae_of_all _ fun _ => hG _))
      obtain ⟨R,X,hR⟩ := exists_analytic_pivotActionPropagation hT S hS hd
      exact ⟨_,fun _ => ⟨hT,L,hL,R L,X L,(hR L hi).1,rfl⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose F hF using hex
  exact ⟨F,hF⟩

end DufetelleMath.Analysis
