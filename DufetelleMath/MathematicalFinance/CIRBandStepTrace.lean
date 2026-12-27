/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBandStep

/-! Continuous trajectories of the physical interval operators. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T s t : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "τ[" t "]" => volume.restrict (Ioc 0 t)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))
local notation "U[" t "]" => (Lp V 2 τ[t] : Type)
local notation "B[" t "]" => (U[t] →L[ℝ] (Lp (V →L[ℝ] ℝ) 2 τ[t] : Type))
local notation "P[" t "]" => C(Icc (0 : ℝ) t,H)
local notation "Path" => (ℝ → ℝ → ℝ)

variable {a : ℝ} {q c r w d p f g Q : ℝ → ℝ → ℝ}
local notation "Op" => (H →L[ℝ] H)
local notation "Step" => IsCIRBandStep hν hr ξ 0 a q c r w d p
local notation "price[" i "]" => fun x => a*(1+w i x)
local notation "cross[" i "]" => fun x => c i x*(1+p i x)

/-- Every independently chosen transition agrees with the continuous
trace of the evolution over the longest interval. -/
theorem cirBandStep_trace {Z : ℝ → Op}
    (h : ∀ b, s ≤ b → b ≤ t → Step s b (Z b))
    (hst : s ≤ t) {L : B[t-s]} {A : ℝ → Y}
    {R : H →L[ℝ] P[t-s]} {X : H →L[ℝ] U[t-s]}
    (hrx : IsPivotActionPropagation (sub_nonneg.mpr hst) S L R X)
    (ha : RepresentsPivotAction L A)
    (hf : ∀ x, IsCIRBandTimeForm hν hr ξ 0 a (q (s+x)) (c (s+x)) (r (s+x))
      (w (s+x)) (d (s+x)) (p (s+x)) (A x))
    (v : H) (u : Icc (0 : ℝ) (t-s)) : Z (s+u.val) v = R v u := by
  have hb : s+u.val ≤ t := (add_le_add_right u.prop.2 s).trans_eq (add_sub_cancel s t)
  have he := h _ (le_add_of_nonneg_right u.prop.1) hb
  refine he.elim fun h₀ hL => hL.elim fun L' hA => hA.elim fun A' ha' => ?_
  have eq := hrx.initial_terminal ha'.1 ha ha'.2.1 (show s+u.val-s ≤ t-s by linarith only [hb])
    (ae_of_all _ fun x => IsCIRBandTimeForm.unique hν hr ξ 0 (ha'.2.2 x) (hf x)) v
  exact eq.trans (congrArg (R v) (Subtype.ext (show s+u.val-s = u.val by ring)))

theorem continuousOn_cirBandSteps {Z : ℝ → Op}
    (h : ∀ b, s ≤ b → b ≤ t → Step s b (Z b))
    (hst : s ≤ t) (v : H) :
    ContinuousOn (fun u => Z (s+u) v) (Icc 0 (t-s)) := by
  have he := h t hst le_rfl
  refine he.elim fun _ hL => hL.elim fun L hA => hA.elim fun A ha =>
    ha.1.elim fun R hX => hX.elim fun X hx => ?_
  refine continuousOn_iff_continuous_domRestrict.mpr ?_
  have hh : (Icc (0 : ℝ) (t-s)).domRestrict (fun u => Z (s+u) v) = ⇑(R v) :=
    funext (cirBandStep_trace hν hr ξ h hst hx.1 ha.2.1 ha.2.2 v)
  rw [hh]
  exact (R v).continuous

end DufetelleMath.MathematicalFinance
