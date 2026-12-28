/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.VerticalPairField

/-! Separate linearity from affine pointwise vertical observations. -/

open Filter MeasureTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {τ : Measure ℝ}
  {X Z : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]

local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => (Lp (H × H) 2 τ : Type)
local notation "A" => (ℝ → Ω → ℝ)
local notation "P" => (Lp H 2 τ : Type)

private theorem verticalLinear (f : X → W) (a : X → A)
    (h : ∀ x, HasVerticalPairField (f x) (a x))
    (ha : ∀ x y, ∀ᵐ t ∂τ, (a x + a y) t =ᵐ[μ] a (x+y) t)
    (hs : ∀ c : ℝ, ∀ x, ∀ᵐ t ∂τ, (c • a x) t =ᵐ[μ] a (c • x) t) :
    IsLinearMap ℝ f :=
  ⟨fun x y => (h _).unique (((h x).add (h y)).congr (ha x y)),
   fun c x => (h _).unique (((h x).smul c).congr (hs c x))⟩

private theorem fieldAdd (u : Z → P) (hu : IsLinearMap ℝ u) (x y : Z) :
    ∀ᵐ t ∂τ, u (x+y) t =ᵐ[μ] u x t + u y t := by
  rw [hu.map_add]
  filter_upwards [Lp.coeFn_add (u x) (u y)] with t ht
  rw [ht,Pi.add_apply]
  exact Lp.coeFn_add _ _

private theorem fieldSmul (u : Z → P) (hu : IsLinearMap ℝ u) (c : ℝ) (x : Z) :
    ∀ᵐ t ∂τ, u (c • x) t =ᵐ[μ] c • ⇑(u x t) := by
  rw [hu.map_smul]
  filter_upwards [Lp.coeFn_smul c (u x)] with t ht
  rw [ht,Pi.smul_apply]
  exact Lp.coeFn_smul _ _

private theorem fieldZero (u : Z → P) (hu : IsLinearMap ℝ u) :
    ∀ᵐ t ∂τ, u 0 t =ᵐ[μ] (0 : Ω → ℝ) := by
  rw [hu.map_zero]
  filter_upwards [Lp.coeFn_zero H 2 τ] with t ht
  rw [ht,Pi.zero_apply]
  exact Lp.coeFn_zero _ _ _

/-- An almost everywhere expression linear in the coefficient and affine in
the two state observations recovers both algebraic identities on L² classes. -/
theorem verticalPairField_linearity (f : X → Z → W) (a b : X → A) (u v : Z → P)
    (ha : ∀ t y, IsLinearMap ℝ fun x => a x t y)
    (hb : ∀ t y, IsLinearMap ℝ fun x => b x t y)
    (hu : IsLinearMap ℝ u) (hv : IsLinearMap ℝ v)
    (h : ∀ x z, HasVerticalPairField (f x z) fun t y =>
      a x t y * (1 + u z t y) + b x t y * v z t y) :
    (∀ z, IsLinearMap ℝ fun x => f x z) ∧
    (∀ x, IsLinearMap ℝ fun z => f x z - f x 0) := by
  constructor
  · intro z
    refine verticalLinear _ _ (fun x => h x z) (fun x w => ?_) (fun c x => ?_)
    · refine ae_of_all _ fun t => ae_of_all _ fun y => ?_
      dsimp only [Pi.add_apply]
      rw [(ha t y).map_add x w,(hb t y).map_add x w]
      ring
    · refine ae_of_all _ fun t => ae_of_all _ fun y => ?_
      dsimp only [Pi.smul_apply]
      rw [(ha t y).map_smul c x,(hb t y).map_smul c x]
      simp only [smul_eq_mul]
      ring
  · intro x
    let d (z : Z) (t : ℝ) (y : Ω) := a x t y * u z t y + b x t y * v z t y
    have hd (z : Z) : HasVerticalPairField (f x z - f x 0) (d z) := by
      refine ((h x z).sub (h x 0)).congr ?_
      filter_upwards [fieldZero u hu,fieldZero v hv] with t ht ht'
      filter_upwards [ht,ht'] with y hy hy'
      dsimp only [Pi.sub_apply,d]
      rw [hy,hy',Pi.zero_apply]
      ring
    refine verticalLinear _ d hd (fun z w => ?_) (fun c z => ?_)
    · filter_upwards [fieldAdd u hu z w,fieldAdd v hv z w] with t ht ht'
      filter_upwards [ht,ht'] with y hy hy'
      dsimp only [Pi.add_apply,d]
      rw [hy,hy',Pi.add_apply,Pi.add_apply]
      ring
    · filter_upwards [fieldSmul u hu c z,fieldSmul v hv c z] with t ht ht'
      filter_upwards [ht,ht'] with y hy hy'
      dsimp only [Pi.smul_apply,d]
      rw [hy,hy',Pi.smul_apply,Pi.smul_apply]
      simp only [smul_eq_mul]
      ring

end DufetelleMath.Analysis
