/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompactFactorLyapunovTests
import DufetelleMath.MathematicalFinance.PerturbedCIRUpperBoundary

/-! Compact tests with the original generator inequalities on a stopped factor interval. -/

open Filter Set
open scoped ContDiff

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- On a positive compact interval, the inverse-power Lyapunov generator
bound is realized by a nonnegative compact smooth test. -/
theorem exists_cirCompactInversePowerLyapunovTest {l r p A B v : ℝ}
    (hl : 0 < l) (hlr : l ≤ r) (hp : 0 < p) (hF : (p+1)*v ≤ 2*A) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ y, 0 ≤ φ y ∧ (0 < y → φ y ≤ y^(-p))) ∧
      ∀ y ∈ Icc l r, φ y = y^(-p) ∧ ∀ b q,
        A-B*y ≤ b → q ≤ v*y →
        q/2*deriv (deriv φ) y+b*deriv φ y ≤ p*B*φ y := by
  obtain ⟨φ,hSmooth,hCompact,hBounds,hTest⟩ := exists_cirCompactInversePowerTest p hl hlr
  refine ⟨φ,hSmooth,hCompact,hBounds,fun y hy => ⟨(hTest y hy).1,?_⟩⟩
  intro b q hb hq
  rw [(hTest y hy).1,(hTest y hy).2.1,(hTest y hy).2.2,add_comm]
  exact cirBoundary_inversePower_generator_le (hl.trans_le hy.1) hp hb hq hF

/-- On the same interval, a nonnegative compact smooth test gives the
linear Lyapunov generator bound for an affine upper drift bound. -/
theorem exists_cirCompactLinearLyapunovTest {l r B : ℝ} (hl : 0 < l) (hlr : l ≤ r) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ y, 0 ≤ φ y ∧ (0 < y → φ y ≤ 1+y)) ∧ ∀ y ∈ Icc l r,
      φ y = 1+y ∧ ∀ b q, b ≤ B*(1+y) →
        q/2*deriv (deriv φ) y+b*deriv φ y ≤ B*φ y := by
  let f (y : ℝ) := 1+y
  have hf : ContDiff ℝ ∞ f := by fun_prop
  obtain ⟨φ,hSmooth,hCompact,_,hBounds,hNear⟩ :=
    exists_cirCompactFactorTest hf.contDiffOn (fun y hy => add_nonneg zero_le_one hy.le) hl hlr
  refine ⟨φ,hSmooth,hCompact,hBounds,fun y hy => ⟨(hNear y hy).eq_of_nhds,?_⟩⟩
  intro b q hb
  have he (z : ℝ) : deriv f z = 1 := (hasDerivAt_const z (1 : ℝ) |>.add (hasDerivAt_id z)).deriv.trans (zero_add _)
  have he₂ : deriv (deriv f) y = 0 := by simp [show deriv f = fun _ => 1 from funext he]
  rw [(hNear y hy).eq_of_nhds,(hNear y hy).deriv_eq,(hNear y hy).deriv.deriv_eq,he,he₂,mul_zero,zero_add,mul_one]
  exact hb

end DufetelleMath.MathematicalFinance
