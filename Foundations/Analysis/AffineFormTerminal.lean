/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.LinearPivotAction
import Foundations.Analysis.PivotTerminalComposition

/-! Local analytic dependence of a chosen terminal operator on an affine family of forms. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

open TopologicalSpace
variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace V] [SeparableSpace V]
local notation "τ[" T "]" => volume.restrict (Ioc (0:ℝ) T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "Form" => (V →L[ℝ] Y)
local notation "B[" T "]" => ((Lp V 2 τ[T] : Type _) →L[ℝ] (Lp Y 2 τ[T] : Type _))
variable {H D : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
local notation "Op" => (H →L[ℝ] H)

private theorem analytic_linear_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : F) (L : E →L[ℝ] F) {g : D → E} {d : D} (hg : AnalyticAt ℝ g d) :
    AnalyticAt ℝ (fun p => A + L (g p)) d :=
  analyticAt_const.add ((L.analyticAt (g d)).comp hg)

theorem analyticAt_terminal_of_representation {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H)
    (hS : Function.Injective S) (hd : DenseRange S)
    (a : D → ℝ → Form) (G : D → B[T]) {d : D} (han : AnalyticAt ℝ G d)
    (he : ∀ p, RepresentsPivotAction (G p) (a p))
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k) (hG : IsPivotActionGarding S (G d) κ k)
    {Z : D → Op}
    (hZ : ∀ᶠ p in 𝓝 d, ∃ U : B[T], RepresentsPivotAction U (a p) ∧
      IsPivotActionTerminal hT S U (Z p)) : AnalyticAt ℝ Z d := by
  have hex := exists_analytic_pivotActionTerminal hT S hS hd G han hκ hk hG
  let W := hex.choose
  have hw : AnalyticAt ℝ W d := hex.choose_spec.1
  have eq : W =ᶠ[𝓝 d] Z := by
    filter_upwards [hZ,hex.choose_spec.2] with p hp hterm
    exact hterm.unique hp.choose_spec.2 (he p) hp.choose_spec.1 (ae_of_all _ fun _ => rfl)
  exact hw.congr eq

omit [CompleteSpace V] [SeparableSpace V] in
theorem RepresentsPivotAction.sum {T : ℝ} {a b : ℝ → Form} {A L : B[T]}
    (ha : RepresentsPivotAction A a) (hb : RepresentsPivotAction L b) :
    RepresentsPivotAction (A + L) (fun t => a t + b t) := by
  intro u
  have he := Lp.coeFn_add (A u) (L u)
  exact (he.and ((ha u).and (hb u))).mono fun t ht =>
    ht.1.trans (congrArg₂ (·+·) ht.2.1 ht.2.2)

omit [CompleteSpace V] [SeparableSpace V] in
set_option backward.isDefEq.respectTransparency false in
theorem analytic_pivotAction_sum {T : ℝ} (a : ℝ → Form) (b : E → ℝ → Form)
    (A : B[T]) (L : E →L[ℝ] B[T])
    (hA : RepresentsPivotAction A a) (hL : ∀ x, RepresentsPivotAction (L x) (b x))
    {g : D → E} {d : D} (hg : AnalyticAt ℝ g d) :
    ∃ G : D → B[T], AnalyticAt ℝ G d ∧
      ∀ p, RepresentsPivotAction (G p) (fun t => a t + b (g p) t) := by
  have han := analytic_linear_add (F:=B[T]) A L hg
  exact ⟨_,han,fun p => hA.sum (hL (g p))⟩

/-- Analytic dependence of an already chosen terminal operator. Only
the forms themselves are required to depend affinely on the parameters.
Agreement of the time graph with the affine representation is local. -/
theorem analyticAt_terminal_of_affine_forms {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H)
    (hS : Function.Injective S) (hd : DenseRange S)
    (a : ℝ → Form) (b : E → ℝ → Form)
    (ha : ∀ v w, Measurable (fun t => a t v w))
    (hm : ∀ x v w, Measurable (fun t => b x t v w))
    (hl : ∀ t x y (r : ℝ), b (x+r • y) t = b x t + r • b y t)
    {M K : ℝ} (hc : ∀ t, ‖a t‖ ≤ M) (hb : ∀ t x, ‖b x t‖ ≤ K*‖x‖)
    {g : D → E} {d : D} (hg : AnalyticAt ℝ g d)
    {κ k : ℝ} (hκ : 0 < κ) (hk : 0 ≤ k)
    (hG : ∀ᵐ t ∂τ[T], ∀ v, κ * ‖v‖^2 ≤ (a t + b (g d) t) v v + k/2 * ‖S v‖^2)
    {Z : D → Op}
    (hZ : ∀ᶠ p in 𝓝 d, ∃ U : B[T], RepresentsPivotAction U (fun t => a t + b (g p) t) ∧
      IsPivotActionTerminal hT S U (Z p)) : AnalyticAt ℝ Z d := by
  have ha' := exists_pivotAction_of_measurable (T:=T) a ha (ae_of_all _ hc)
  let A := ha'.choose
  have hA : RepresentsPivotAction A a := ha'.choose_spec
  have hl' := exists_linearPivotAction T b hm hl hb
  let L := hl'.choose
  have hL : ∀ x, RepresentsPivotAction (L x) (b x) := hl'.choose_spec
  have hn := analytic_pivotAction_sum (T:=T) a b A L hA hL hg
  have hga := (hn.choose_spec.2 d).garding S hG
  exact analyticAt_terminal_of_representation hT S hS hd
    (fun p t => a t + b (g p) t) hn.choose hn.choose_spec.1 hn.choose_spec.2 hκ hk hga hZ

end DufetelleMath.Analysis
