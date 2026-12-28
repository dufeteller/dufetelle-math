/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BoundedPivotAction
import Foundations.Analysis.AnalyticPivotAction

/-! Lifting affine perturbations of measurable forms to time L² operators. -/

open TopologicalSpace Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {T : ℝ}

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "F" => (Lp Y 2 τ : Type _)
local notation "U" => (Lp V 2 τ : Type _)
local notation "B" => (U →L[ℝ] F)

theorem RepresentsPivotAction.congr {a b : ℝ → V →L[ℝ] Y} {L : B}
    (h : RepresentsPivotAction L a)
    (he : a =ᵐ[τ] b) : RepresentsPivotAction L b := by
  intro u
  exact ((h u).and he).mono fun t ht => ht.1.trans (congrArg (fun f : V →L[ℝ] Y => f (u t)) ht.2)

theorem RepresentsPivotAction.sub {a b : ℝ → V →L[ℝ] Y} {L M : B}
    (h : RepresentsPivotAction L a)
    (g : RepresentsPivotAction M b) : RepresentsPivotAction (L-M) (fun t => a t-b t) := by
  intro u
  change ∀ᵐ t ∂τ, (L u-M u) t = a t (u t)-b t (u t)
  filter_upwards [h u,g u,Lp.coeFn_sub (L u) (M u)] with t hl hm ht
  exact ht.trans (congrArg₂ (· - ·) hl hm)

theorem RepresentsPivotAction.add {a b : ℝ → V →L[ℝ] Y} {L M : B}
    (h : RepresentsPivotAction L a)
    (g : RepresentsPivotAction M b) : RepresentsPivotAction (L+M) (fun t => a t+b t) := by
  intro u
  change ∀ᵐ t ∂τ, (L u+M u) t = a t (u t)+b t (u t)
  filter_upwards [h u,g u,Lp.coeFn_add (L u) (M u)] with t hl hm ht
  exact ht.trans (congrArg₂ (· + ·) hl hm)

theorem RepresentsPivotAction.smul {a : ℝ → V →L[ℝ] Y} {L : B}
    (h : RepresentsPivotAction L a)
    (r : ℝ) : RepresentsPivotAction (r • L) (fun t => r • a t) := by
  intro u
  change ∀ᵐ t ∂τ, (r • L u) t = r • a t (u t)
  filter_upwards [h u,Lp.coeFn_smul r (L u)] with t hl ht
  exact ht.trans (congrArg (r • ·) hl)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem analyticAt_of_linear_difference {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (X : E → W) (d : E →ₗ[ℝ] W)
    (he : ∀ x, d x = X x-X 0) (C : ℝ) (hn : ∀ x, ‖d x‖ ≤ C*‖x‖) (y : E) :
    AnalyticAt ℝ X y := by
  let L := d.mkContinuous C hn
  have ha : AnalyticAt ℝ (fun x => L x+X 0) y := (L.analyticAt y).add analyticAt_const
  have heq : (fun x => L x+X 0) = X := funext fun x => (congrArg (· + X 0) (he x)).trans
    (sub_add_cancel _ _)
  exact heq ▸ ha

/-- The exceptional set may depend on the parameter. Uniform control
of the slice differences is enough for operator-norm continuity. -/
theorem exists_affine_pivotAction (A : E → ℝ → V →L[ℝ] Y)
    (G : ℝ → E →L[ℝ] V →L[ℝ] Y)
    (h : ∀ x, ∃ X : B, RepresentsPivotAction X (A x))
    (hg : ∀ x, ∀ᵐ t ∂τ, A x t-A 0 t = G t x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, ∀ᵐ t ∂τ, ‖A x t-A 0 t‖ ≤ C*‖x‖) :
    ∃ X : E → B, (∀ x, RepresentsPivotAction (X x) (A x)) ∧
      (∀ x, ‖X x-X 0‖ ≤ C*‖x‖) ∧ ∀ x, AnalyticAt ℝ X x := by
  choose X hX using h
  have he (x : E) : RepresentsPivotAction (X x-X 0) (fun t => G t x) :=
    ((hX x).sub (hX 0)).congr (hg x)
  let d : E →ₗ[ℝ] B :=
    { toFun := fun x => X x-X 0
      map_add' := fun x y => (he (x+y)).unique (((he x).add (he y)).congr
        (Eventually.of_forall fun t => (map_add (G t) x y).symm))
      map_smul' := fun r x => (he (r • x)).unique (((he x).smul r).congr
        (Eventually.of_forall fun t => (map_smul (G t) r x).symm)) }
  have hn (x : E) : ‖d x‖ ≤ C*‖x‖ :=
    ((hX x).sub (hX 0)).norm_le (mul_nonneg hC (norm_nonneg _)) (hb x)
  refine ⟨X,hX,hn,?_⟩
  exact analyticAt_of_linear_difference X d (fun _ => rfl) C hn

end DufetelleMath.Analysis
