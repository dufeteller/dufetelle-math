/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Corollaries.Components

/-!
# Integrability at time zero
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Corollaries
noncomputable section

namespace Powers
namespace Series
variable {d : Model} {μ : ProbabilityMeasure (ℝ × ℝ)} {ν t y : ℝ} (S : Series d μ ν)

theorem int_term (n : ℕ) :
    Integrable (fun w => S.F n (0,w.2)) (μ : Measure (ℝ × ℝ)) := by
  have h := S.initial
  exact (((integrable_const (1:ℝ)).add (h.moment (show 0 ≤ q ν n by
    linarith [q_ge S.index n]))).add (h.inverse _ (p_pos S.index n)
      (p_lt S.index n))).const_mul (S.coeff n 0)

theorem int_bound (n : ℕ) :
    (∫ w, ‖S.F n (0,w.2)‖ ∂(μ : Measure (ℝ × ℝ))) ≤ (1/2)^n := by
  simp only [F,scale,coeff,mul_zero,exp_zero,mul_one,norm_mul,Real.norm_eq_abs,
    abs_of_pos (S.term n).posa,integral_const_mul]
  simpa only [Real.norm_eq_abs] using (S.term n).init

theorem int_U :
    Integrable (fun w => S.U (0,w.2)) (μ : Measure (ℝ × ℝ)) := by
  apply (integrable_const (1:ℝ)).add
  let f := fun (n : ℕ) (w : ℝ × ℝ) => S.F n (0,w.2)
  let m := (μ : Measure (ℝ × ℝ))
  have hs : Summable (fun n => ∫ w, ‖f n w‖ ∂m) :=
    .of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      S.int_bound summable_geometric_two
  have he := hasSum_integral_of_summable_integral_norm (F := f) (μ := m) S.int_term hs
  have low (n : ℕ) : 0 < ∫ w, f n w ∂m := by
    have hh : (∫ _w, S.coeff n 0 ∂m) ≤ ∫ w, f n w ∂m := by
      apply integral_mono_ae (integrable_const _) (S.int_term n)
      filter_upwards [S.initial.support] with w hw
      exact le_mul_of_one_le_right (S.coeff_pos n 0).le (one hw)
    simp only [m,integral_const,probReal_univ,one_smul] at hh
    exact (S.coeff_pos n 0).trans_le hh
  have hl := (low 0).trans_le (he.summable.le_tsum 0 (fun n _ => (low n).le))
  rw [he.tsum_eq] at hl
  exact of_not_not fun h => hl.ne' (integral_undef h)

end Series

end Powers

end
end LSV.Interval.Corollaries
