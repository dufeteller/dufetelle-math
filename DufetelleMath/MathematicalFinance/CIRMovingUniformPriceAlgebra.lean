/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingUniformPricePath

/-! Product and addition for derivatives continuous in time in the uniform price norm. -/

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

theorem HasCIRUniformPricePath.add (hf : HasCIRUniformPricePath n f)
    (hg : HasCIRUniformPricePath n g) :
    HasCIRUniformPricePath n (fun t x => f t x + g t x) := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨A,hA⟩ := hf.value
    obtain ⟨B,hB⟩ := hg.value
    exact hasCIRUniformPricePath_zero (A+B) (fun t x => congrArg₂ (·+·) (hA t x) (hB t x))
  | succ n ih =>
    obtain ⟨A,hA⟩ := hf.value
    obtain ⟨B,hB⟩ := hg.value
    refine hasCIRUniformPricePath_succ (A+B) (fun t x => congrArg₂ (·+·) (hA t x) (hB t x))
      (fun t => (hf.differentiable t).add (hg.differentiable t)) ?_
    have he : (fun t => deriv (fun x => f t x + g t x)) =
        fun t x => deriv (f t) x + deriv (g t) x := by
      funext t x
      exact (((hf.differentiable t x).hasDerivAt).add (hg.differentiable t x).hasDerivAt).deriv
    rw [he]
    exact ih hf.priceDeriv hg.priceDeriv

theorem HasCIRUniformPricePath.neg (hf : HasCIRUniformPricePath n f) :
    HasCIRUniformPricePath n (fun t x => - f t x) := by
  induction n generalizing f with
  | zero =>
    obtain ⟨A,hA⟩ := hf.value
    exact hasCIRUniformPricePath_zero (-A) (fun t x => congrArg Neg.neg (hA t x))
  | succ n ih =>
    obtain ⟨A,hA⟩ := hf.value
    refine hasCIRUniformPricePath_succ (-A) (fun t x => congrArg Neg.neg (hA t x))
      (fun t => (hf.differentiable t).neg) ?_
    have he : (fun t => deriv (fun x => -f t x)) = fun t x => -deriv (f t) x := by
      funext t x
      exact (hf.differentiable t x).hasDerivAt.neg.deriv
    rw [he]
    exact ih hf.priceDeriv

theorem HasCIRUniformPricePath.mul (hf : HasCIRUniformPricePath n f)
    (hg : HasCIRUniformPricePath n g) :
    HasCIRUniformPricePath n (fun t x => f t x * g t x) := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨A,hA⟩ := hf.value
    obtain ⟨B,hB⟩ := hg.value
    exact hasCIRUniformPricePath_zero (A*B) (fun t x => congrArg₂ (·*·) (hA t x) (hB t x))
  | succ n ih =>
    obtain ⟨A,hA⟩ := hf.value
    obtain ⟨B,hB⟩ := hg.value
    refine hasCIRUniformPricePath_succ (A*B) (fun t x => congrArg₂ (·*·) (hA t x) (hB t x))
      (fun t => (hf.differentiable t).mul (hg.differentiable t)) ?_
    have he : (fun t => deriv (fun x => f t x * g t x)) =
        fun t x => deriv (f t) x * g t x + f t x * deriv (g t) x := by
      funext t x
      exact ((hf.differentiable t x).hasDerivAt.mul (hg.differentiable t x).hasDerivAt).deriv
    rw [he]
    exact (ih hf.priceDeriv hg.lower).add (ih hf.lower hg.priceDeriv)

end DufetelleMath.MathematicalFinance
