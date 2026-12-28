/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Quadratic equations for the state and the increments of the two scalar multipliers. -/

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
local notation "H" => fst ℝ A U
local notation "V" => (fst ℝ X (A × A)).comp (snd ℝ A U)
local notation "Z" => (snd ℝ X (A × A)).comp (snd ℝ A U)
local notation "I" => ContinuousLinearMap.id ℝ

noncomputable section

/-- Both variations of a scalar quotient at the unit profile. -/
def cirPriceVariation : A →L[ℝ] (A × A) :=
  (I A).prod ((1/2 : ℝ) • I A)

/-- A state displacement induces the corresponding two linear moment variations. -/
def cirStateVariation : X →L[ℝ] U :=
  (I X).prod (cirPriceVariation.comp (p-k))

/-- The state and profile displacement associated to a scalar forcing pair. -/
def cirPairVariation : (A × A) →L[ℝ] U :=
  (cirStateVariation p k).comp L + inr ℝ X (A × A)

/-- The linear market term of the system. -/
def cirMarketVariation : A →L[ℝ] U :=
  (cirPairVariation p k L).comp cirPriceVariation

private def postcompose₂ {F G J : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup J] [NormedSpace ℝ J]
    (T : G →L[ℝ] J) (W : F →L[ℝ] F →L[ℝ] G) : F →L[ℝ] F →L[ℝ] J :=
  (compL ℝ F G J T).comp W

/-- The nonlinear part of the denominator-cleared equation for the price increment. -/
def cirRatioInteraction : E →L[ℝ] E →L[ℝ] A :=
  (mul ℝ A).bilinearComp H (p.comp V) -
    (mul ℝ A).bilinearComp ((fst ℝ A A).comp Z) (k.comp V)

/-- The pair of corrections after taking out both first variations. -/
def cirPairInteraction : E →L[ℝ] E →L[ℝ] (A × A) :=
  postcompose₂ cirPriceVariation (cirRatioInteraction p k) -
    postcompose₂ ((1/2 : ℝ) • inr ℝ A A)
      ((mul ℝ A).bilinearComp ((snd ℝ A A).comp Z) ((snd ℝ A A).comp Z))

/-- Bilinear part of the simultaneous state and multiplier equations. -/
def cirQuadraticInteraction : E →L[ℝ] E →L[ℝ] U :=
  postcompose₂ (cirPairVariation p k L) (cirPairInteraction p k) +
    postcompose₂ (cirStateVariation p k) (B.bilinearComp Z V)

theorem cirRatioInteraction_apply (v w : E) :
    cirRatioInteraction p k v w = v.1 * p w.2.1 - v.2.2.1 * k w.2.1 := rfl

theorem cirPairInteraction_apply (v w : E) :
    cirPairInteraction p k v w = (cirRatioInteraction p k v w,
      (1/2 : ℝ) • (cirRatioInteraction p k v w - v.2.2.2 * w.2.2.2)) := by
  apply Prod.ext
  · change cirRatioInteraction p k v w - (1/2 : ℝ) • (0 : A) = cirRatioInteraction p k v w
    rw [smul_zero,sub_zero]
  · exact (smul_sub (1/2 : ℝ) (cirRatioInteraction p k v w) (v.2.2.2 * w.2.2.2)).symm

theorem cirQuadraticInteraction_apply (v w : E) :
    cirQuadraticInteraction p k L B v w =
      cirPairVariation p k L (cirPairInteraction p k v w) +
      cirStateVariation p k (B v.2.2 w.2.1) := rfl

/-- The state equation after subtracting its derivative in the state variable. -/
def IsCIRQuadraticSolution (f : X) (h : A) (u : U) : Prop :=
  let x := u.1
  let z := u.2.1
  let w := u.2.2
  x = f + L ((z,w) - cirPriceVariation (p x - k x)) + B (z,w) x ∧
  z = h + p x - k x + (h * p x - z * k x) ∧
  w = (1/2 : ℝ) • (h + p x - k x) + (1/2 : ℝ) • (h * p x - z * k x - w*w)

private theorem pair_corrected (h : A) (x : X) (z w : A) :
    (z,w) = cirPriceVariation (p x - k x) +
        (cirPriceVariation h + cirPairInteraction p k (h,x,z,w) (h,x,z,w)) ↔
      z = h + p x - k x + (h * p x - z * k x) ∧
      w = (1/2 : ℝ) • (h + p x - k x) + (1/2 : ℝ) • (h * p x - z * k x - w*w) := by
  rw [cirPairInteraction_apply, cirRatioInteraction_apply,Prod.mk.injEq]
  change (z = p x - k x + (h + (h*p x - z*k x)) ∧
      w = (1/2 : ℝ) • (p x - k x) + ((1/2 : ℝ) • h + (1/2 : ℝ) • (h*p x - z*k x - w*w))) ↔ _
  rw [← add_assoc,add_comm (p x - k x) h,← add_sub_assoc h (p x) (k x),
    ← add_assoc,← smul_add,add_comm (p x - k x) h,← add_sub_assoc h (p x) (k x)]

private theorem split_variations (f x t : X) (v q : A × A) :
    (x,v) = cirStateVariation p k f + cirPairVariation p k L q + cirStateVariation p k t ↔
      x = f + L (v - cirPriceVariation (p x - k x)) + t ∧
        v = cirPriceVariation (p x - k x) + q := by
  let F := cirStateVariation p k
  have he : F f + cirPairVariation p k L q + F t = F (f + L q + t) + (0,q) := by
    change F f + (F (L q) + (0,q)) + F t = _
    rw [← add_assoc,add_right_comm, map_add, map_add]
  rw [he,Prod.ext_iff]
  change x = (f + L q + t) + 0 ∧ v = cirPriceVariation (p (f + L q + t) - k (f + L q + t)) + q ↔ _
  rw [add_zero]
  constructor
  · rintro ⟨rfl,hv⟩
    exact ⟨by rw [hv,add_sub_cancel_left],hv⟩
  · rintro ⟨hx,hv⟩
    rw [hv,add_sub_cancel_left] at hx
    exact ⟨hx,by rw [← hx]; exact hv⟩

/-- Elimination of the triangular first variation gives an equivalent quadratic
fixed-point problem. No smallness hypothesis is needed for this identity. -/
theorem cirQuadraticInteraction_fixed_iff (f : X) (h : A) (u : U) :
    u = cirStateVariation p k f + cirMarketVariation p k L h +
        cirQuadraticInteraction p k L B (h,u) (h,u) ↔
      IsCIRQuadraticSolution p k L B f h u := by
  rcases u with ⟨x,z,w⟩
  rw [cirQuadraticInteraction_apply]
  change (x,z,w) = cirStateVariation p k f + cirPairVariation p k L (cirPriceVariation h) +
    (cirPairVariation p k L (cirPairInteraction p k (h,x,z,w) (h,x,z,w)) +
      cirStateVariation p k (B (z,w) x)) ↔ _
  rw [← add_assoc,add_assoc (cirStateVariation p k f),← map_add,split_variations,pair_corrected]
  rfl

end

end DufetelleMath.MathematicalFinance.BanachLSV
