/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ScalarScores

/-!
# The target estimate including exponent one

Quantify over the actual scalar realization. The constant for score
moments is independent of the starting law. The same Borel representative
works at every positive time and for every finite order.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Direct
noncomputable section

variable {d : Model} {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}

private theorem scaled_score (A : Target d) {r : ℝ} (hr : 1 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ProbabilityMeasure (ℝ × ℝ), ∀ Z : ScalarRealization A μ,
      ∀ t ∈ Ioc 0 d.T,
      Integrable (fun x => |Z.density.score (t,x)|^r) (Z.Q t : Measure ℝ) ∧
        t^(r/2) * (∫ x, |Z.density.score (t,x)|^r ∂(Z.Q t : Measure ℝ)) ≤ C := by
  obtain ⟨C,hC,h⟩ := A.scalar_scores hr
  have hT := d.T_pos
  refine ⟨C*(d.T^(r/2)+1),by positivity,?_⟩
  intro μ Z t ht
  have ht' := ht.1
  obtain ⟨_,_,hi,he⟩ := h μ Z t ht
  refine ⟨hi,(mul_le_mul_of_nonneg_left he (Real.rpow_nonneg ht'.le _)).trans ?_⟩
  rw [mul_left_comm,one_div,Real.inv_rpow ht'.le,mul_add,mul_one,
    mul_inv_cancel₀ (Real.rpow_pos_of_pos ht' _).ne']
  have hr' : 0 < r := zero_lt_one.trans hr
  gcongr
  exact ht.2

/-- Estimate (11) with the full order range. The endpoint follows from
the scaled second moment and the elementary inequality u ≤ 1 + u². -/
theorem score_moments (A : Target d) {r : ℝ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ProbabilityMeasure (ℝ × ℝ), ∀ Z : ScalarRealization A μ,
      ∀ t ∈ Ioc 0 d.T,
      Integrable (fun x => |Z.density.score (t,x)|^r) (Z.Q t : Measure ℝ) ∧
        (∫ x, |Z.density.score (t,x)|^r ∂(Z.Q t : Measure ℝ)) ≤ C / t^(r/2) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    obtain ⟨C,hC,hh⟩ := scaled_score A (r := 2) (by norm_num)
    refine ⟨1+C,by positivity,?_⟩
    intro μ Z t ht
    have ht' := ht.1
    let s (x : ℝ) := |Z.density.score (t,x)|
    let ν := (Z.Q t : Measure ℝ)
    have hm : Measurable s := by
      have hm' : Measurable (fun x : ℝ => Z.density.score (t,x)) :=
        Z.density.score_measurable.comp (measurable_const.prodMk measurable_id)
      exact continuous_abs.measurable.comp hm'
    obtain ⟨hi,hb⟩ := hh μ Z t ht
    have hi' : Integrable (fun x => s x ^ 2) ν := by
      simpa only [s,ν,Real.rpow_two] using hi
    have hb' : t * (∫ x, s x ^ 2 ∂ν) ≤ C := by
      simpa only [s,ν,div_self (by norm_num : (2:ℝ) ≠ 0),Real.rpow_one,Real.rpow_two] using hb
    let a := t^((1:ℝ)/2)
    have ha : 0 < a := Real.rpow_pos_of_pos ht' _
    have ha' : a^2 = t := by rw [show a = sqrt t from (sqrt_eq_rpow _).symm,sq_sqrt ht'.le]
    have hdom (x : ℝ) : a*s x ≤ 1 + t*s x^2 := by
      have he : (a*s x)^2 = t*s x^2 := by rw [mul_pow,ha']
      nlinarith only [he,sq_nonneg (a*s x - 1/2)]
    have hi'' : Integrable (fun x => 1 + t*s x^2) ν :=
      (integrable_const _).fun_add (hi'.const_mul _)
    have hs : Integrable s ν := by
      refine (hi''.div_const a).mono' hm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (show 0 ≤ s x from abs_nonneg _)]
      exact (le_div_iff₀' ha).mpr (hdom x)
    have hl := integral_mono (hs.const_mul a) hi'' hdom
    rw [integral_const_mul,integral_add (integrable_const _) (hi'.const_mul _),integral_const_mul,
      integral_const,probReal_univ,one_smul] at hl
    simp only [Real.rpow_one]
    exact ⟨hs,(le_div_iff₀' ha).mpr (hl.trans (add_le_add_right hb' _))⟩
  obtain ⟨C,hC,hh⟩ := scaled_score A h
  exact ⟨C,hC,fun μ Z t ht => ⟨(hh μ Z t ht).1,
    (le_div_iff₀' (Real.rpow_pos_of_pos ht.1 _)).mpr (hh μ Z t ht).2⟩⟩

end
end LSV.Interval.Direct
