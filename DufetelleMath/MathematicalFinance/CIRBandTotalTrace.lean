/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandActionRecovery
import Foundations.Analysis.PivotShiftTrace
import DufetelleMath.MathematicalFinance.CIRPhysicalJetTypes

/-! Evolution of a shifted light state under the actual interval operators. -/

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {ν rate T s t : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μe" => cirEnergyMeasure ν rate 0 false
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "U[" t "]" => (Lp V 2 τ[t] : Type)
local notation "B[" t "]" => (U[t] →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))
local notation "P[" t "]" => C(Icc (0 : ℝ) t,H)
local notation "Path" => (ℝ → ℝ → ℝ)

local notation "Θ" => Icc (0 : ℝ) T
local notation "Op" => (H →L[ℝ] H)
local notation "G" => cirPhysicalJetTimeGraph ν rate 0 T false
variable {a : ℝ} {q c r w d p f g Q : ℝ → ℝ → ℝ}

local notation "Step" => IsCIRBandStep hν hr ξ 0 a q c r w d p
local notation "Form[" i "]" => IsCIRBandTimeForm hν hr ξ 0 a (q i) (c i) (r i) (w i) (d i) (p i)

theorem IsCIRBandStep.initial {Z : Op} (h : Step 0 T Z) (hT : 0 ≤ T) :
    ∃ (L : B[T]) (A : ℝ → Y), IsPivotActionTerminal hT S L Z ∧
      RepresentsPivotAction L A ∧ ∀ x, Form[x] (A x) := by
  let Good (s : ℝ) := ∃ (hs : 0 ≤ s) (L : B[s]) (A : ℝ → Y),
    IsPivotActionTerminal hs S L Z ∧ RepresentsPivotAction L A ∧ ∀ x, Form[x] (A x)
  have he : Good (T-0) := by
    refine h.elim fun ht hL => hL.elim fun L hA => hA.elim fun A ha =>
      ⟨sub_nonneg.mpr ht,L,A,ha.1,ha.2.1,fun x => ?_⟩
    simpa only [zero_add] using ha.2.2 x
  rw [sub_zero] at he
  exact he.choose_spec

/-- An evolving correction to a fixed initial vector is the same as
the positive interval action from that vector, simultaneously at every date. -/
theorem cirBandStep_shiftedTrace (hT : 0 ≤ T) {Z : ℝ → Op}
    (h : ∀ t, 0 ≤ t → Step 0 t (Z t)) (v : V) (x : G)
    (he : ∀ᵐ t ∂τ[T], ∀ A : Y, Form[t] A → x.val.2 t + A (v+x.val.1 t) = 0)
    (t : Θ) : Z t.val (S v) = S v + (zeroTraceTimeEnergyEmbedding hT S x).val.1 t := by
  have hh := IsCIRBandStep.initial hν hr ξ (h T hT) hT
  refine hh.elim fun L hA => hA.elim fun A ha => ha.1.elim fun R hX => hX.elim fun X hx => ?_
  have hi := IsCIRBandStep.initial hν hr ξ (h t.val t.prop.1) t.prop.1
  refine hi.elim fun L' hA' => hA'.elim fun A' ha' => ?_
  have eq := hx.1.initial_terminal ha'.1 ha.2.1 ha'.2.1 t.prop.2
    (ae_of_all _ fun u => IsCIRBandTimeForm.unique hν hr ξ 0 (ha'.2.2 u) (ha.2.2 u)) (S v)
  exact eq.trans (hx.1.shiftedTrace ha.2.1 v x (he.mono fun u hu => hu _ (ha.2.2 u)) t)

theorem cirBandStep_totalTrace (hT : 0 ≤ T) {Z : ℝ → Op}
    (h : ∀ t, 0 ≤ t → Step 0 t (Z t)) (v : V) (x : G)
    (href : IsCIRBandReference ν rate T Q f) (hpos : ∀ t ∈ Ioo 0 T, ∀ z, 0 < Q t z)
    (hp : IsCIRBandProfile T q c r w d p f g) {F D : ℝ → ℝ → ℝ}
    (hm : IsCIRMovingRatio T F D)
    (hF : ∀ t ∈ Icc 0 T, ∀ z, F t z = Q t z / cirPriceBandWeight 0 z)
    (he : ∀ᵐ t ∂τ[T], IsCIRGeneratorEquationAt hν hr ξ (fun z => a*(1+w t z))
      (fun z => c t z*(1+p t z)) (F t) (D t) (v+x.val.1 t) (x.val.2 t)) (t : Θ) :
    Z t.val (S v) = S v + (zeroTraceTimeEnergyEmbedding hT S x).val.1 t := by
  refine cirBandStep_shiftedTrace hν hr ξ hT h v x ?_ t
  have hi : ∀ᵐ u ∂τ[T], u ∈ Ioo 0 T := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  refine (he.and hi).mono fun u hu A hA => ?_
  have h₀ := Ioo_subset_Icc_self hu.2
  have hf : F u = f u := funext fun z => (hF u h₀ z).trans ((href u h₀).2 z).symm
  have hd := hm.eq_derivative hp.1 hF (fun i hi => (href i hi).2) hu.2
  have hact := (congrArg₂ (fun l k => IsCIRGeneratorEquationAt hν hr ξ
    (fun z => a*(1+w u z)) (fun z => c u z*(1+p u z)) l k
    (v+x.val.1 u) (x.val.2 u)) hf hd).mp hu.1
  have hprof := hp.2 u hu.2
  have hp₀ (z : ℝ) : 0 < f u z :=
    lt_of_lt_of_eq (div_pos (hpos u hu.2 z) (show 0 < cirPriceBandWeight 0 z from Real.exp_pos _))
      ((href u h₀).2 z).symm
  exact IsCIRGeneratorEquationAt.bandAction hν hr ξ (a := a) (q := q u) (c := c u)
    (r := r u) (w := w u) (d := d u) (p := p u) (A := A) (u := v+x.val.1 u) (du := x.val.2 u)
    hact hA hprof.1 hprof.2.1 hp₀ hprof.2.2.2.2.1 hprof.2.2.2.2.2

end DufetelleMath.MathematicalFinance
