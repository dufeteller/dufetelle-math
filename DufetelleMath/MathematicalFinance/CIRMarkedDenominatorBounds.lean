/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalMomentExpansion

/-! A common quantitative lower bound for perturbed relative denominators. -/

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.MathematicalFinance.BanachLSV

open DufetelleMath.Analysis

variable {X Y Z Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D : PointwiseBanachAlgebraData Y Ω) [CompleteSpace Y]

/-- Pointwise control including the mixed term, in terms of just the state and
perturbation norms and the four constants in the reconstruction. -/
theorem cirMarkedDenominator_bounds (Q : X →L[ℝ] Y) (L : Z →L[ℝ] Y) (F : Z →L[ℝ] X →L[ℝ] Y)
    {K M R : ℝ} (hQ : ‖Q‖ ≤ K) (hL : ‖L‖ ≤ M*R) (hF : ‖F‖ ≤ M)
    (u : X) (e : Z) (h : (D.bound : ℝ) * (K*‖u‖ + M*‖e‖*(R + ‖u‖)) ≤ 1/2) (t : Ω) :
    1/2 ≤ 1 + D.eval (Q u + (L e + F e u)) t ∧
      1 + D.eval (Q u + (L e + F e u)) t ≤ 3/2 := by
  let y := Q u + (L e + F e u)
  have he : |D.eval y t| ≤ (D.bound : ℝ) * ‖y‖ :=
    norm_algHom_apply_le (PointwiseBanachAlgebra.evalAlgHom (D := D) t)
      (PointwiseBanachAlgebra.ofBaseCLM D y)
  have hy : ‖y‖ ≤ K*‖u‖ + M*‖e‖*(R + ‖u‖) := by
    refine (norm_add_le _ _).trans (add_le_add
      ((Q.le_opNorm u).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg u))) ?_)
    rw [mul_add,mul_right_comm M ‖e‖ R]
    exact (norm_add_le _ _).trans (add_le_add
      ((L.le_opNorm e).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg e)))
      ((F.le_opNorm₂ e u).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hF (norm_nonneg e)) (norm_nonneg u))))
  have hb := abs_le.mp (he.trans ((mul_le_mul_of_nonneg_left hy D.bound.coe_nonneg).trans h))
  change 1/2 ≤ 1 + D.eval y t ∧ 1 + D.eval y t ≤ 3/2
  constructor <;> linarith [hb.1,hb.2]

end DufetelleMath.MathematicalFinance.BanachLSV
