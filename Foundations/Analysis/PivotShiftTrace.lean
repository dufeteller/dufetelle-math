/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTraceTimeEnergyEmbedding
import Foundations.Analysis.PivotActionRestriction

/-! Identification of a homogeneous pivot propagation with a shifted zero-trace solve. -/

open Filter MeasureTheory Set

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} {hT : 0 ≤ T} {S : V →L[ℝ] H}

local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "B" => (Lp V 2 τ →L[ℝ] Lp Y 2 τ)
local notation "P" => C(Icc (0 : ℝ) T,H)

/-- A zero-trace correction solving the equation after adding the initial
state gives the propagated pivot vector at every time, including the endpoints. -/
theorem IsPivotActionPropagation.shiftedTrace
    {L : B} {R : H →L[ℝ] P} {X : H →L[ℝ] Lp V 2 τ} {a : ℝ → V →L[ℝ] Y}
    (h : IsPivotActionPropagation hT S L R X) (ha : RepresentsPivotAction L a)
    (U : V) (g : zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S) 0)
    (he : ∀ᵐ t ∂τ, g.val.2 t + a t (U+g.val.1 t) = 0)
    (t : Icc (0 : ℝ) T) :
    R (S U) t = S U + (zeroTraceTimeEnergyEmbedding hT S g).val.1 t := by
  let c := Lp.const 2 τ U
  let u := c + g.val.1
  have hu : ∀ᵐ s ∂τ, u s = U + g.val.1 s := by
    filter_upwards [Lp.coeFn_add c g.val.1,Lp.coeFn_const 2 τ U] with s hs hc
    exact hs.trans (congrArg (· + g.val.1 s) hc)
  have hd : g.val.2 = -(L u) := by
    apply Lp.ext
    filter_upwards [he,hu,ha u,Lp.coeFn_neg (L u)] with s h₁ h₂ h₃ h₄
    rw [h₄,Pi.neg_apply,h₃,h₂]
    exact eq_neg_of_add_eq_zero_left h₁
  let J := hilbertPivotMass S
  let M := J.compLpL 2 τ
  have hc : M c = Lp.const 2 τ (initialPivotDual S (S U)) := by
    apply Lp.ext
    filter_upwards [J.coeFn_compLpL c,Lp.coeFn_const 2 τ U,
      Lp.coeFn_const 2 τ (initialPivotDual S (S U))] with s hs hc h₀
    exact hs.trans ((congrArg J hc).trans h₀.symm)
  have hsol : IsPivotActionSolution S L (S U) u := by
    have hg : M g.val.1 - timePrimitiveLp 0 g.val.2 = 0 := g.prop
    change M (c + g.val.1) - Lp.const 2 τ (initialPivotDual S (S U)) = timePrimitiveLp 0 (-(L u))
    rw [map_add M,hc,add_sub_cancel_left,← hd]
    exact sub_eq_zero.mp hg
  have hx := (h.2.2 (S U) u).mp hsol
  obtain ⟨g',hr,hg',hd'⟩ := h.affine U
  rw [← hx] at hg' hd'
  have heq : g' = g := by
    refine Subtype.ext (Prod.ext (Lp.ext ?_) (hd'.trans hd.symm))
    exact (hg'.and hu).mono fun s hs => add_left_cancel (hs.1.symm.trans hs.2)
  rw [hr,heq]
  rfl

end DufetelleMath.Analysis
