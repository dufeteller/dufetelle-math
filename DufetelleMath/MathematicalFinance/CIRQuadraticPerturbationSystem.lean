/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRQuadraticRadius
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The denominator-cleared CIR system with a marked variance contribution and an extra source. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

variable {A X : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p k : X →L[ℝ] A) (L : (A × A) →L[ℝ] X) (B : (A × A) →L[ℝ] X →L[ℝ] X)

local notation "U" => (X × A × A)

private theorem variationPair (f : X) (h : A) (t : X) (x : X) (v q : A × A) :
    (x,v) = cirStateVariation p k f + cirMarketVariation p k L h +
      (cirPairVariation p k L q + cirStateVariation p k t) ↔
    x = f + L (v - cirPriceVariation (p x - k x)) + t ∧
      v = cirPriceVariation (p x - k x) + (cirPriceVariation h + q) := by
  let w := cirPriceVariation h + q
  let r := f + L w + t
  have he : cirStateVariation p k f + cirMarketVariation p k L h +
      (cirPairVariation p k L q + cirStateVariation p k t) =
      cirStateVariation p k r + (0,w) := by
    change cirStateVariation p k f + cirPairVariation p k L (cirPriceVariation h) +
      (cirPairVariation p k L q + cirStateVariation p k t) = _
    rw [← add_assoc,add_assoc (cirStateVariation p k f),← map_add]
    change cirStateVariation p k f + (cirStateVariation p k (L w) + (0,w)) +
      cirStateVariation p k t = _
    rw [← add_assoc,add_right_comm, ← map_add, ← map_add]
  rw [he,Prod.ext_iff]
  change x = r + 0 ∧ v = cirPriceVariation (p r - k r) + w ↔ _
  rw [add_zero]
  constructor
  · rintro ⟨hx,hv⟩
    rw [hx,hv,add_sub_cancel_left]
    exact ⟨rfl,rfl⟩
  · rintro ⟨hx,hv⟩
    rw [hv,add_sub_cancel_left] at hx
    exact ⟨hx,by rw [← show x = r from hx]; exact hv⟩

private theorem markedPair (a b h m z w : A) :
    (z,w) = cirPriceVariation (a - b) + (cirPriceVariation (h - (1+z)*m) +
      (h*a - z*b,(1/2 : ℝ) • (h*a - z*b - w*w))) ↔
      (1+z)*(1+b+m) = (1+h)*(1+a) ∧ (1+w)^2 = 1+z := by
  rw [Prod.mk.injEq]
  let t := a - b + (h - (1+z)*m + (h*a - z*b))
  have hz : z = t ↔ (1+z)*(1+b+m) = (1+h)*(1+a) := by
    rw [← sub_eq_zero,← sub_eq_zero (a := (1+z)*(1+b+m))]
    have eq : z - t = (1+z)*(1+b+m) - (1+h)*(1+a) := by unfold t; ring
    rw [eq]
  change z = t ∧ w = (1/2 : ℝ) • (a - b) +
    ((1/2 : ℝ) • (h - (1+z)*m) + (1/2 : ℝ) • (h*a - z*b - w*w)) ↔ _
  rw [← hz]
  apply and_congr_right
  intro hzt
  have hw : w = (1/2 : ℝ) • (a - b) +
      ((1/2 : ℝ) • (h - (1+z)*m) + (1/2 : ℝ) • (h*a - z*b - w*w)) ↔ w+w = t - w*w := by
    unfold t
    constructor
    · intro he
      exact (congrArg₂ (· + ·) he he).trans (by module)
    · intro he
      calc
        w = (1/2 : ℝ) • (w+w) := by module
        _ = _ := by rw [he]; module
  rw [hw,← hzt]
  rw [← sub_eq_zero,← sub_eq_zero (a := (1+w)^2)]
  have he : w+w-(z-w*w) = (1+w)^2 - (1+z) := by ring
  rw [he]

/-- The state equation and the two exact scalar equations. The mark m is
the change in the relative variance denominator. -/
def IsCIRPerturbedSystem (f : X) (h m : A) (u : U) : Prop :=
  u.1 = f + L (u.2 - cirPriceVariation (p u.1 - k u.1)) + B u.2 u.1 ∧
    (1+u.2.1)*(1+k u.1+m) = (1+h)*(1+p u.1) ∧ (1+u.2.2)^2 = 1+u.2.1

/-- Preconditioning changes only the linear market slot in the augmented
system. Its bilinear interaction keeps its original norm bound. -/
theorem cirPerturbedSystem_fixed_iff (f : X) (h m : A) (u : U) :
    u = cirStateVariation p k f + cirMarketVariation p k L (h - (1 + u.2.1)*m) +
        cirQuadraticInteraction p k L B (h,u) (h,u) ↔
      IsCIRPerturbedSystem p k L B f h m u := by
  rcases u with ⟨x,z,w⟩
  rw [cirQuadraticInteraction_apply,variationPair,cirPairInteraction_apply,cirRatioInteraction_apply]
  exact and_congr_right fun _ => markedPair (p x) (k x) h m z w

end DufetelleMath.MathematicalFinance.BanachLSV
