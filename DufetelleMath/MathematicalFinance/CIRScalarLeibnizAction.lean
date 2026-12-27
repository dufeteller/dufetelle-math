/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRScalarPairStateSource
import Foundations.Analysis.DiagonalPairFamily
import Foundations.Analysis.AnalyticLeibnizAction

/-! Reconstruction of a joint flux increment from its two terms in the price product rule. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {D Z X Y : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]

local notation "Str[" E "]" => (Σ G : NormedAddCommGroup E, @NormedSpace ℝ E _ G.toSeminormedAddCommGroup)
local notation "Pure" => (Z → Z → Y → Prop)
local notation "Inter" => (Z → Z → X → Y → Prop)
local notation "Diag" => (D → Y → Y → Prop)

/-- The first term multiplies a differentiated expression by the joint
coefficient. The second multiplies the principal term by its price derivative. -/
def IsScalarLeibnizAction (δ : Str[Y]) (R₀ R₁ : Pure) (Q₀ Q₁ : Inter) (P₀ P₁ : Diag)
    (d : D) (z p : Z) (x : X) (v : Y) : Prop :=
  letI := δ.1
  ∃ (u₀ u₁ w₀ w₁ v₀ v₁ : Y),
    R₀ z p u₀ ∧ R₁ z p u₁ ∧ Q₀ z p x w₀ ∧ Q₁ z p x w₁ ∧
    P₀ d (u₀+w₀) v₀ ∧ P₁ d (u₁+w₁) v₁ ∧ v = v₀ + v₁

/-- A single analytic source in the native spaces, with an explicit bound
linear in the joint direction and affine in the state norm. -/
def HasScalarLeibnizAction (σ : Str[Z]) (ρ : Str[X]) (δ : Str[Y])
    (R₀ R₁ : Pure) (Q₀ Q₁ : Inter) (P₀ P₁ : Diag) (k l C : ℝ) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := ρ.1
  letI := ρ.2
  letI := δ.1
  letI := δ.2
  ∃ S : D → (Z × Z) → X → Y,
    (∀ p, AnalyticAt ℝ (fun v : D × (Z × Z) × X => S v.1 v.2.1 v.2.2) p) ∧
    (∀ d z x, ‖S d z x‖ ≤ C*‖d‖*‖z‖*(k+l*‖x‖)) ∧ (∀ z x, S 0 z x = 0) ∧
    ∀ d z p x, IsScalarLeibnizAction δ R₀ R₁ Q₀ Q₁ P₀ P₁ d z p x (S d (z,p) x)

theorem hasScalarLeibnizAction_of_operators (σ : Str[Z]) (ρ : Str[X]) (δ : Str[Y])
    (R₀ R₁ : Pure) (Q₀ Q₁ : Inter) (P₀ P₁ : Diag) (k₀ k₁ l₀ l₁ C : ℝ)
    (h₀ : HasBoundedScalarPairSource σ δ R₀ k₀)
    (h₁ : HasBoundedScalarPairSource σ δ R₁ k₁)
    (g₀ : HasBoundedScalarPairStateSource σ ρ δ Q₀ l₀)
    (g₁ : HasBoundedScalarPairStateSource σ ρ δ Q₁ l₁)
    (a : HasDiagonalPairFamily δ P₀ C) (b : HasDiagonalPairFamily δ P₁ C) :
    HasScalarLeibnizAction σ ρ δ R₀ R₁ Q₀ Q₁ P₀ P₁ (k₀+k₁) (l₀+l₁) C := by
  let _ := σ.1
  let _ := σ.2
  let _ := ρ.1
  let _ := ρ.2
  let _ := δ.1
  let _ := δ.2
  obtain ⟨L,hL,rL⟩ := h₀
  obtain ⟨N,hN,rN⟩ := h₁
  obtain ⟨F,hF,rF⟩ := g₀
  obtain ⟨G,hG,rG⟩ := g₁
  obtain ⟨A,hA,rA⟩ := a
  obtain ⟨B,hB,rB⟩ := b
  have he := analyticLeibnizAction L N F G A B hL hN hF hG hA hB
  refine ⟨fun d z x => A d (L z + F z x) + B d (N z + G z x),he.1,he.2.1,he.2.2,?_⟩
  intro d z p x
  exact ⟨_,_,_,_,_,_,rL z p,rN z p,rF z p x,rG z p x,rA d _,rB d _,rfl⟩

end DufetelleMath.MathematicalFinance
