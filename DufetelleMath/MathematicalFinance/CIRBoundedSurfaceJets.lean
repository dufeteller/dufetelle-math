/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBoundedSurfaceShift
import Foundations.Analysis.HigherTranslationDerivatives
import Foundations.Analysis.UniformRealJets

/-! Supremum norm derivatives of the translated coefficient, including the case of a Lipschitz last price derivative. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Θ : Type*} [TopologicalSpace Θ] {M : ℝ}
local notation "X" => BoundedContinuousFunction (Θ × ℝ) ℝ

structure CIRBoundedPriceDerivatives (n : ℕ) (M : ℝ) (f : Θ → ℝ → ℝ) : Prop where
  continuous : ∀ k ≤ n, ∀ x, Continuous (fun t => iteratedDeriv k (f t) x)
  bounded : ∀ k ≤ n, ∀ t x, ‖iteratedDeriv k (f t) x‖ ≤ M
  differentiable : ∀ k < n, ∀ t, Differentiable ℝ (iteratedDeriv k (f t))
  lipschitz : ∀ k ≤ n, ∀ t x y,
    ‖iteratedDeriv k (f t) x - iteratedDeriv k (f t) y‖ ≤ M * |x-y|

variable {n : ℕ} {f : Θ → ℝ → ℝ}

theorem CIRBoundedPriceDerivatives.exists_shift (hf : CIRBoundedPriceDerivatives n M f)
    (hm : 0 ≤ M) :
    ∃ b : ℝ → X, (∀ h t x, b h (t,x) = f t (x+h)) ∧ ContDiff ℝ n b ∧
      ∀ k ≤ n, ‖iteratedDeriv k b 0‖ ≤ M := by
  let a (k : ℕ) (z : Θ × ℝ) := iteratedDeriv k (f z.1) z.2
  have hc (k : ℕ) (hk : k ≤ n) : Continuous (a k) := by
    refine continuous_prod_of_continuous_lipschitzWith' _ ⟨M,hm⟩ ?_ (hf.continuous k hk)
    intro t
    refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
    rw [Real.norm_eq_abs (x-y)]
    exact hf.lipschitz k hk t x y
  let b (k : ℕ) : X := BoundedContinuousFunction.ofNormedAddCommGroup (a (min k n))
    (hc _ (min_le_right _ _)) M (fun z => hf.bounded _ (min_le_right _ _) z.1 z.2)
  have he (k : ℕ) (hk : k ≤ n) (t : Θ) (x : ℝ) : b k (t,x) = iteratedDeriv k (f t) x := by
    change iteratedDeriv (min k n) (f t) x = _
    rw [min_eq_left hk]
  have hl (k : ℕ) (hk : k ≤ n) (t : Θ) (x y : ℝ) :
      ‖b k (t,x)-b k (t,y)‖ ≤ M*|x-y| := by
    rw [he k hk,he k hk]
    exact hf.lipschitz k hk t x y
  have hd (k : ℕ) (hk : k < n) :
      HasDerivAt (fun h => cirBoundedSurfaceShift h (b k)) (b (k+1)) 0 := by
    refine hasDerivAt_cirBoundedSurfaceShift _ _ hm ?_ (hl (k+1) hk)
    intro t x
    rw [show (fun y => b k (t,y)) = iteratedDeriv k (f t) from funext (he k hk.le t),
      he (k+1) hk,iteratedDeriv_succ]
    exact (hf.differentiable k hk t x).hasDerivAt
  have hj := contDiff_translationOrbit_of_derivativeChain cirBoundedSurfaceShift
    cirBoundedSurfaceShift_add b n (fun k hk =>
      continuous_cirBoundedSurfaceShift _ hm (hl k hk)) hd
  refine ⟨_,?_,hj.1,?_⟩
  · intro h t x
    exact (he 0 (Nat.zero_le n) t (x+h)).trans (congrFun iteratedDeriv_zero _)
  · intro k hk
    rw [hj.2 k hk]
    apply (BoundedContinuousFunction.norm_le hm).mpr
    intro z
    change ‖b k (z.1,z.2+0)‖ ≤ M
    rw [he k hk]
    exact hf.bounded k hk _ _

end DufetelleMath.MathematicalFinance
