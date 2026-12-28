/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.VerticalPairLinearity
import Foundations.Analysis.ObservedOddFlux
import Mathlib.Analysis.Analytic.Linear

/-! Reconstruction of analytic vertical currents from separating Bochner observations. -/

open Filter MeasureTheory

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {Ω ι X Z Y : Type} [MeasurableSpace Ω] {μ : ι → Measure Ω} {τ : Measure ℝ}
  [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "H[" i "]" => (Lp ℝ 2 (μ i) : Type)
local notation "W[" i "]" => (Lp (H[i] × H[i]) 2 τ : Type)
local notation "A" => (ℝ → Ω → ℝ)
local notation "P[" i "]" => (Lp H[i] 2 τ : Type)
local notation "Structure[" E "]" => (Σ G : NormedAddCommGroup E, @NormedSpace ℝ E _ G.toSeminormedAddCommGroup)

/-- A family with a linear reference and a bilinear interaction after a
prescribed analytic coefficient transformation. -/
def HasAnalyticVerticalFamily (σ : Structure[Z]) (δ : Structure[Y]) (Φ : X → X)
    (Q : X → Z → Y → Prop) (C R : ℝ) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ (L : X →L[ℝ] Y) (F : X →L[ℝ] Z →L[ℝ] Y), ‖L‖ ≤ C*R ∧ ‖F‖ ≤ C ∧
    (∀ v, AnalyticAt ℝ (fun w : X × Z => L (Φ w.1) + F (Φ w.1) w.2) v) ∧
    ∀ x z, Q x z (L (Φ x) + F (Φ x) z)

section
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem linearByProjection {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : ∀ i, Y → W[i]) (hp : ∀ i, IsLinearMap ℝ (p i))
    (he : ∀ y y', (∀ i, p i y = p i y') → y = y')
    (f : V → Y) (h : ∀ i, IsLinearMap ℝ (fun x => p i (f x))) : IsLinearMap ℝ f := by
  constructor
  · intro x y
    exact he _ _ fun i => ((h i).map_add x y).trans ((hp i).map_add _ _).symm
  · intro c x
    exact he _ _ fun i => ((h i).map_smul c x).trans ((hp i).map_smul _ _).symm

private theorem linearFromFields (p : ∀ i, Y → W[i]) (hp : ∀ i, IsLinearMap ℝ (p i))
    (he : ∀ y y', (∀ i, p i y = p i y') → y = y')
    (a b : X → A) (ha : ∀ t y, IsLinearMap ℝ fun x => a x t y)
    (hb : ∀ t y, IsLinearMap ℝ fun x => b x t y)
    (u v : ∀ i, Z → P[i]) (hu : ∀ i, IsLinearMap ℝ (u i)) (hv : ∀ i, IsLinearMap ℝ (v i))
    (f : X → Z → Y) (h : ∀ x z i, HasVerticalPairField (p i (f x z)) fun t y =>
      a x t y * (1 + u i z t y) + b x t y * v i z t y) :
    (∀ z, IsLinearMap ℝ fun x => f x z) ∧
    (∀ x, IsLinearMap ℝ fun z => f x z - f x 0) := by
  have H (i : ι) := verticalPairField_linearity (fun x z => p i (f x z)) a b (u i) (v i)
    ha hb (hu i) (hv i) (fun x z => h x z i)
  refine ⟨fun z => linearByProjection p hp he _ (fun i => (H i).1 z),
    fun x => linearByProjection p hp he _ (fun i => ?_)⟩
  simp only [(hp i).map_sub]
  exact (H i).2 x

end

/-- Linearity in a specified normed structure, evaluated in a single fiber. -/
def IsVerticalReadLinear {E G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (δ : Structure[E]) (p : E → G) : Prop :=
  letI := δ.1
  letI := δ.2
  IsLinearMap ℝ p

/-- Coordinate law on the inhomogeneous state with no additional regularity
of the pointwise representatives. -/
def HasVerticalRead (p : ∀ i, Y → W[i]) (a b : X → A) (u v : ∀ i, Z → P[i])
    (x : X) (z : Z) (y : Y) : Prop :=
  ∀ i, HasVerticalPairField (p i y) fun t r =>
    a x t r * (1 + u i z t r) + b x t r * v i z t r

private theorem oddLinear (Ψ : X → X) (hΨ : ∀ x, (2 : ℝ)⁻¹ • (Ψ x - Ψ (-x)) = x)
    (a : X → ℝ) (ha : IsLinearMap ℝ a) (x : X) :
    (2 : ℝ)⁻¹ * (a (Ψ x) - a (Ψ (-x))) = a x :=
  (congrArg ((2 : ℝ)⁻¹ * ·) (ha.map_sub _ _).symm).trans
    ((ha.map_smul _ _).symm.trans (congrArg a (hΨ x)))

/-- The odd part at the auxiliary coefficient scale supplies both operators.
The same physical observations identify the solution after any analytic
coefficient substitution, including all its weak derivatives. -/
theorem hasAnalyticVerticalFamily_of_reads
    (σ : Structure[Z]) (δ : Structure[Y]) (Φ Ψ : X → X)
    (hΦ : ∀ x, AnalyticAt ℝ Φ x) (hΨ : ∀ x, (2 : ℝ)⁻¹ • (Ψ x - Ψ (-x)) = x)
    (p : ∀ i, Y → W[i]) (hp : ∀ i, IsVerticalReadLinear δ (p i))
    (he : ∀ y y', (∀ i, p i y = p i y') → y = y')
    (a b : X → A) (ha : ∀ t y, IsLinearMap ℝ fun x => a x t y)
    (hb : ∀ t y, IsLinearMap ℝ fun x => b x t y)
    (u v : ∀ i, Z → P[i]) (hu : ∀ i, IsVerticalReadLinear σ (u i))
    (hv : ∀ i, IsVerticalReadLinear σ (v i))
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (Q : X → Z → Y → Prop)
    (h : letI := σ.1; letI := δ.1; ∀ x z, ∃ y,
      (‖x‖ ≤ 1 → ‖y‖ ≤ C*‖x‖*(R + ‖z‖)) ∧ HasVerticalRead p a b u v (Ψ x) z y)
    (hq : ∀ x z, ∃ y, Q x z y ∧ HasVerticalRead p a b u v (Φ x) z y) :
    HasAnalyticVerticalFamily σ δ Φ Q C R := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  have hl (i : ι) : IsLinearMap ℝ (p i) := hp i
  choose U hU hval using h
  have odd (x : X) (z : Z) : HasVerticalRead p a b u v x z (oddFluxPart U x z) := by
    intro i
    rw [oddFluxPart,(hl i).map_smul,(hl i).map_sub]
    refine (((hval x z i).sub (hval (-x) z i)).smul _).congr ?_
    refine ae_of_all _ fun t => ae_of_all _ fun r => ?_
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    have h₁ := oddLinear Ψ hΨ (fun w => a w t r) (ha t r) x
    have h₂ := oddLinear Ψ hΨ (fun w => b w t r) (hb t r) x
    rw [← h₁,← h₂]
    ring
  have hlin := linearFromFields p hl he a b ha hb u v hu hv (oddFluxPart U) odd
  have result := exists_continuousAffineBilinear_of_oddFlux U hC hR hU hlin.1 hlin.2
  refine result.elim fun L hL => hL.elim fun F hF =>
    ⟨L,F,hF.1,hF.2.1,fun w => ?_,fun x z => ?_⟩
  · have hs : AnalyticAt ℝ (fun w : X × Z => Φ w.1) w := (hΦ w.1).comp analyticAt_fst
    exact ((L.analyticAt _).comp hs).add
      ((F.analyticAt_bilinear (Φ w.1,w.2)).comp₂ hs analyticAt_snd)
  · refine (hq x z).elim fun y hy => ?_
    rw [hF.2.2,he _ y (fun i => (odd (Φ x) z i).unique (hy.2 i))]
    exact hy.1

end DufetelleMath.Analysis
