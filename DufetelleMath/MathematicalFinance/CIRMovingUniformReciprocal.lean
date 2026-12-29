/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingUniformPriceAlgebra

/-! Price derivatives of the reciprocal of a uniformly positive reference path. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Θ : Type*} [MetricSpace Θ] {n : ℕ} {f g : Θ → ℝ → ℝ}
local notation "U" => BoundedContinuousFunction ℝ ℝ
local notation "dx[" a "]" => fun t => deriv ((a) t)

theorem HasCIRUniformPricePath.inv (hf : HasCIRUniformPricePath n f)
    {a₀ : ℝ} (h : 0 < a₀) (he : ∀ t x, a₀ ≤ f t x) :
    HasCIRUniformPricePath n (fun t x => (f t x)⁻¹) := by
  induction n with
  | zero =>
    obtain ⟨A,hA⟩ := hf.value
    obtain ⟨B,hB⟩ := exists_cirMovingContinuousReciprocal A hA h he
    exact hasCIRUniformPricePath_zero B hB
  | succ n ih =>
    obtain ⟨A,hA⟩ := hf.value
    obtain ⟨B,hB⟩ := exists_cirMovingContinuousReciprocal A hA h he
    have d (t : Θ) (x : ℝ) :=
      (hf.differentiable t x).hasDerivAt.inv (h.trans_le (he t x)).ne'
    refine hasCIRUniformPricePath_succ B hB (fun t x => (d t x).differentiableAt) ?_
    have e : (fun t => deriv (fun x => (f t x)⁻¹)) =
        fun t x => -deriv (f t) x * ((f t x)⁻¹ * (f t x)⁻¹) := by
      funext t x
      exact (d t x).deriv.trans (by rw [div_eq_mul_inv,sq,mul_inv])
    rw [e]
    have hi := ih hf.lower
    exact hf.priceDeriv.neg.mul (hi.mul hi)

theorem HasCIRUniformPricePath.restrict {Θ' : Type*} [MetricSpace Θ']
    (hf : HasCIRUniformPricePath n f) (ι : C(Θ',Θ)) :
    HasCIRUniformPricePath n (f ∘ ι) := by
  refine ⟨fun k hk => ?_,fun k hk t => hf.2 k hk (ι t)⟩
  obtain ⟨A,hA⟩ := hf.1 k hk
  exact ⟨A.comp ι,fun t => hA (ι t)⟩

end DufetelleMath.MathematicalFinance
