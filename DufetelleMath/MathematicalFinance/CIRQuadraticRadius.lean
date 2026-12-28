/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRQuadraticBudget
import Foundations.Analysis.UniformQuadraticBranch

/-! Uniform radii for the preconditioned quadratic equations. -/

open Metric

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open ContinuousLinearMap

variable {A X : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p k : X →L[ℝ] A) (L : (A × A) →L[ℝ] X) (B : (A × A) →L[ℝ] X →L[ℝ] X)

local notation "U" => (X × A × A)
local notation "E" => (A × U)

/-- Common radii for the augmented unknown, the market, and the additive state forcing. -/
structure IsCIRQuadraticRadius (M K N r d δ : ℝ) : Prop where
  state_pos : 0 < r
  market_pos : 0 < d
  forcing_pos : 0 < δ
  market_le : d ≤ r
  half : r ≤ 1/2
  moments : M*r ≤ 1/2
  interaction : cirQuadraticInteractionBudget M K N*r ≤ 1/8
  market : cirPairVariationBudget M K*d ≤ r/4
  forcing : cirStateVariationBudget M*δ ≤ r/4

private theorem shrinkBudget {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ c*r ≤ ε := by
  refine ⟨ε/(c+1),by positivity,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < c+1)]
  linarith

/-- Only the bounds of the three types of operators are used in choosing the radii.
The state radius can be made smaller than any prescribed positive number. -/
theorem exists_cirQuadraticRadius {M K N ε : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (hε : 0 < ε) : ∃ r d δ, IsCIRQuadraticRadius M K N r d δ ∧ r ≤ ε := by
  have hs : 0 ≤ cirStateVariationBudget M := by unfold cirStateVariationBudget; positivity
  have hg : 0 ≤ cirPairVariationBudget M K := by unfold cirPairVariationBudget; positivity
  have hb : 0 ≤ cirQuadraticInteractionBudget M K N := by unfold cirQuadraticInteractionBudget; positivity
  obtain ⟨a,ha,h₁⟩ := shrinkBudget hM (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨b,hb',h₂⟩ := shrinkBudget hb (by norm_num : (0 : ℝ) < 1/8)
  let r := min (min a b) (min ε (1/2))
  have hr : 0 < r := lt_min (lt_min ha hb') (lt_min hε (by norm_num))
  obtain ⟨d,hd,h₃⟩ := shrinkBudget hg (by positivity : 0 < r/4)
  obtain ⟨δ,hδ,h₄⟩ := shrinkBudget hs (by positivity : 0 < r/4)
  have hl : r ≤ min a b := min_le_left _ _
  have hu : r ≤ min ε (1/2) := min_le_right _ _
  exact ⟨r,min d r,δ,⟨hr,lt_min hd hr,hδ,min_le_right _ _,hu.trans (min_le_right _ _),
    (mul_le_mul_of_nonneg_left (hl.trans (min_le_left _ _)) hM).trans h₁,
    (mul_le_mul_of_nonneg_left (hl.trans (min_le_right _ _)) hb).trans h₂,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hg).trans h₃,h₄⟩,hu.trans (min_le_left _ _)⟩

variable [CompleteSpace A] [CompleteSpace X] {M K N r d δ : ℝ}

/-- The simultaneous augmented state is analytic on the open market ball,
and is the only solution in the closed augmented ball, including at the boundary. -/
theorem exists_analytic_cirQuadraticSolution (hp : ‖p‖ ≤ M) (hk : ‖k‖ ≤ M) (hL : ‖L‖ ≤ K)
    (hB : ‖B‖ ≤ N) (hr : IsCIRQuadraticRadius M K N r d δ) (f : X) (hf : ‖f‖ ≤ δ) :
    ∃ u : A → U, AnalyticOnNhd ℝ u (ball 0 d) ∧ ∀ h ∈ closedBall (0 : A) d,
      u h ∈ closedBall (0 : U) r ∧ IsCIRQuadraticSolution p k L B f h (u h) ∧
        ∀ x ∈ closedBall (0 : U) r, IsCIRQuadraticSolution p k L B f h x → x = u h := by
  have hm := (norm_nonneg p).trans hp
  have hs : 0 ≤ cirStateVariationBudget M := by unfold cirStateVariationBudget; positivity
  have hforce := (norm_cirStateVariation_le p k hp hk f).trans
    ((mul_le_mul_of_nonneg_left hf hs).trans hr.forcing)
  obtain ⟨u,ha,hu⟩ := DufetelleMath.Analysis.exists_analytic_uniform_quadratic_branch
    (cirMarketVariation p k L) (cirQuadraticInteraction p k L B)
    (norm_cirMarketVariation_le p k L hp hk hL) (norm_cirQuadraticInteraction_le p k L B hp hk hL hB)
    hr.state_pos hr.interaction hr.market_pos hr.market_le hr.market _ hforce
  refine ⟨u,ha,fun h hh => ?_⟩
  obtain ⟨hx,he,huniq⟩ := hu h hh
  exact ⟨hx,(cirQuadraticInteraction_fixed_iff p k L B f h _).mp he,
    fun x hx' he' => huniq x hx' ((cirQuadraticInteraction_fixed_iff p k L B f h _).mpr he')⟩

end DufetelleMath.MathematicalFinance.BanachLSV
