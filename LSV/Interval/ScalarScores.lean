/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.BorelScore
import LSV.Interval.ScalarScoreBound

/-!
# Scalar regularity for the target actually used by the finite systems

At every strictly positive time the continuous mixture itself is locally
absolutely continuous. Its logarithmic derivative is represented by one
Borel field simultaneously for every exponent. All estimates are uniform
in the joint initial law.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {A : Target d} {μ : ProbabilityMeasure (ℝ × ℝ)}

theorem Target.scalar_scores (A : Target d) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ProbabilityMeasure (ℝ × ℝ), ∀ Z : ScalarRealization A μ,
      ∀ t ∈ Ioc 0 d.T,
      (∀ a b, AbsolutelyContinuousOnInterval (fun x => Z.density.q (t,x)) a b) ∧
      (∀ᵐ x ∂volume, HasDerivAt (fun y => Z.density.q (t,y))
        (Z.density.q (t,x) * Z.density.score (t,x)) x) ∧
      Integrable (fun x => |Z.density.score (t,x)|^r) (Z.Q t : Measure ℝ) ∧
        (∫ x, |Z.density.score (t,x)|^r ∂(Z.Q t : Measure ℝ)) ≤ C * (1 + (1/t)^(r/2)) := by
  have hrs := Real.HolderConjugate.conjExponent hr
  obtain ⟨C,hC,h⟩ := A.score_bound hrs
  refine ⟨C,hC,fun μ Z t ht => Z.density.score_of_bound ht (h μ Z t ht) hrs ?_⟩
  have ht' := ht.1
  positivity

theorem ScalarRealization.price_derivative (Z : ScalarRealization A μ) {t : ℝ}
    (ht : t ∈ Ioc 0 d.T) :
    (∀ a b, AbsolutelyContinuousOnInterval (fun x => Z.density.q (t,x)) a b) ∧
    ∀ᵐ x ∂volume, HasDerivAt (fun y => Z.density.q (t,y))
      (Z.density.q (t,x) * Z.density.score (t,x)) x := by
  obtain ⟨_,_,hh⟩ := A.scalar_scores (r := 2) (by norm_num)
  exact ⟨(hh μ Z t ht).1,(hh μ Z t ht).2.1⟩

theorem Target.weighted_scores (A : Target d) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ProbabilityMeasure (ℝ × ℝ), ∀ Z : ScalarRealization A μ,
      ∀ t ∈ Ioc 0 d.T, Integrable (fun x => |t*Z.density.score (t,x)|^r) (Z.Q t : Measure ℝ) ∧
        (∫ x, |t*Z.density.score (t,x)|^r ∂(Z.Q t : Measure ℝ)) ≤ C := by
  obtain ⟨C,hC,h⟩ := A.scalar_scores hr
  have hT := d.T_pos
  refine ⟨C * (d.T^r + d.T^(r/2)),by positivity,fun μ Z t ht => ?_⟩
  have ht' := ht.1
  have hr' := zero_lt_one.trans hr
  obtain ⟨_,_,hi,he⟩ := h μ Z t ht
  simp only [abs_mul,abs_of_pos ht',Real.mul_rpow ht'.le (abs_nonneg _)]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ht'.le r)).trans ?_
  have hsmall : t^r * (1/t)^(r/2) = t^(r/2) := by
    rw [one_div,Real.inv_rpow ht'.le,← Real.rpow_neg ht'.le,← Real.rpow_add ht',
      show r + -(r/2) = r/2 by ring]
  calc
    _ = C * (t^r + t^r * (1/t)^(r/2)) := by ring
    _ ≤ _ := by
      rw [hsmall]
      exact mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow ht'.le ht.2 hr'.le)
        (Real.rpow_le_rpow ht'.le ht.2 (half_pos hr').le)) hC.le

end
end LSV.Interval
