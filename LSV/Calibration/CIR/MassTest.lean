/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassLaw

/-!
# Testing the values and derivatives of logarithmic expressions along a curve
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Truncated
open scoped ContDiff
variable {ι : Type} [Fintype ι] {p q : ι → ℝ} {a b : ι → ℝ}

namespace Expr
variable (u : Expr ι) (j : ι) (v : ι → ℝ)


variable (g : ι → Test) {z : ℝ × ℝ} {x : ℝ} {f : ℝ → ι → ℝ}

omit [Fintype ι] in
theorem test_eval (he : ∀ i k, log (p i) - log (p k) = (g i).value z - (g k).value z) :
    u.eval p = (u.test g).value z := by
  induction u with
  | const _ => rfl
  | ratio i k _ => simp only [eval,he,test,Test.sub,Test.constant]
  | minus _ _ h₁ h₂ => simp only [eval,test,Test.sub,h₁,h₂]
  | plus _ _ h₁ h₂ => simp only [eval,test,Test.plus,h₁,h₂]
  | times _ _ h₁ h₂ => simp only [eval,test,Test.mul,h₁,h₂]
  | apply _ _ _ h => simp only [eval,test,Test.apply,h]

omit [Fintype ι] in
theorem test_deriv
    (he : ∀ i k, log (f x i) - log (f x k) = (g i).value z - (g k).value z)
    (hd : ∀ i k, HasDerivAt (fun t => log (f t i) - log (f t k)) ((g i).dx z-(g k).dx z) x) :
    HasDerivAt (fun t => u.eval (f t)) ((u.test g).dx z) x := by
  induction u with
  | const _ => exact hasDerivAt_const _ _
  | ratio i k c =>
    simp only [test,Test.sub,Test.constant,sub_zero]
    exact (hd i k).sub_const c
  | minus _ _ h₁ h₂ => exact h₁.sub h₂
  | plus _ _ h₁ h₂ => exact h₁.add h₂
  | times u w h₁ h₂ =>
    have hh := h₁.fun_mul h₂
    rw [u.test_eval g he,w.test_eval g he] at hh
    exact hh
  | apply F hF u h =>
    have hh := ((hF.differentiable (by simp)) _).hasDerivAt.comp x h
    rw [u.test_eval g he] at hh
    exact hh

variable [DecidableEq ι]

theorem test_sum
    (he : ∀ i k, log (f x i) - log (f x k) = (g i).value z - (g k).value z)
    (hd : ∀ i k, HasDerivAt (fun t => log (f t i) - log (f t k)) ((g i).dx z-(g k).dx z) x) :
    ((u.variation j v).test g).dx z = ∑ i, ((u.variation j (basis i)).test g).dx z * v i := by
  have hh := (u.variation j v).test_deriv g he hd
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    ((u.variation j (basis i)).test_deriv g he hd).mul_const (v i))
  refine hh.unique ?_
  simpa only [← variation_sum] using hs

end Expr

end Truncated
end
end LSV.Calibration.CIR
