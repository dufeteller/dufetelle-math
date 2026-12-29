/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingScalarBounds

/-! Price derivative bounds for pointwise sums, products and affine combinations. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ι Θ : Type*} [MetricSpace Θ] {n : ℕ} {f g : ι → Θ → ℝ → ℝ}
local notation "Dx[" u "]" => fun (i : ι) (t : Θ) => deriv ((u) i t)

theorem HasCIRPriceDerivatives.add (hf : HasCIRPriceDerivatives n f)
    (hg : HasCIRPriceDerivatives n g) :
    HasCIRPriceDerivatives n (fun i t x => f i t x + g i t x) := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨A,hA,hf',fb,fl⟩ := hasCIRPriceDerivatives_zero_iff.mp hf
    obtain ⟨B,hB,hg',gb,gl⟩ := hasCIRPriceDerivatives_zero_iff.mp hg
    refine hasCIRPriceDerivatives_zero_iff.mpr ⟨A+B,add_nonneg hA hB,
      fun i x => (hf' i x).add (hg' i x),?_,?_⟩
    · exact fun i t x => (norm_add_le _ _).trans (add_le_add (fb i t x) (gb i t x))
    · intro i t x y
      rw [add_sub_add_comm,add_mul]
      exact (norm_add_le _ _).trans (add_le_add (fl i t x y) (gl i t x y))
  | succ n ih =>
    refine HasCIRPriceDerivatives.succ ?_ (ih hf.priceDeriv hg.priceDeriv)
      (fun i t x => (hf.differentiable i t x).hasDerivAt.fun_add (hg.differentiable i t x).hasDerivAt)
    have h := ih (hf.of_le (Nat.le_succ n)) (hg.of_le (Nat.le_succ n))
    exact h.of_le (Nat.zero_le n)

theorem HasCIRPriceDerivatives.mul (hf : HasCIRPriceDerivatives n f)
    (hg : HasCIRPriceDerivatives n g) :
    HasCIRPriceDerivatives n (fun i t x => f i t x * g i t x) := by
  induction n generalizing f g with
  | zero => exact hf.mul_zero hg
  | succ n ih =>
    have h₁ := ih hf.priceDeriv (hg.of_le (Nat.le_succ n))
    have h₂ := ih (hf.of_le (Nat.le_succ n)) hg.priceDeriv
    exact ((hf.of_le (Nat.zero_le _)).mul_zero (hg.of_le (Nat.zero_le _))).succ
      (h₁.add h₂) (fun i t x =>
        (hf.differentiable i t x).hasDerivAt.fun_mul (hg.differentiable i t x).hasDerivAt)

theorem HasCIRPriceDerivatives.const_mul (hf : HasCIRPriceDerivatives n f) (c : ℝ) :
    HasCIRPriceDerivatives n (fun i t x => c * f i t x) :=
  (hasCIRPriceDerivatives_const n c).mul hf

theorem HasCIRPriceDerivatives.mul_const (hf : HasCIRPriceDerivatives n f) (c : ℝ) :
    HasCIRPriceDerivatives n (fun i t x => f i t x * c) :=
  hf.mul (hasCIRPriceDerivatives_const n c)

theorem HasCIRPriceDerivatives.sub (hf : HasCIRPriceDerivatives n f)
    (hg : HasCIRPriceDerivatives n g) :
    HasCIRPriceDerivatives n (fun i t x => f i t x - g i t x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.const_mul (-1))

end DufetelleMath.MathematicalFinance
