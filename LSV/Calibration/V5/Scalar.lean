/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScoreBands
import LSV.Interval.ScalarScores
import Foundations.MeasureTheory.PositiveMoments

/-!
# The scalar estimate (15) for the earlier target class

Derive the dyadic statement, including j = 1, for the Borel version of
the score on the actual price marginal. The order and the band constant
are independent of the joint initial law.
-/

open MeasureTheory Set Real LSV.Interval
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Interval.Model} {A : Interval.Target d}
  {μ : ProbabilityMeasure (ℝ × ℝ)}

def scoreMoment (Z : ScalarRealization A μ) (j t : ℝ) :=
  ∫ x, |Z.density.score (t,x)|^j ∂(Z.Q t : Measure ℝ)

theorem score_measurable (Z : ScalarRealization A μ) (j : ℝ) :
    Measurable (scoreMoment Z j) := by
  let F (z : ℝ × C(Icc (0:ℝ) d.T,ℝ)) :=
    |Z.density.score (z.1,z.2 (scalarTimeClamp d.T d.T_pos.le z.1))|^j
  have he (t : ℝ) : scoreMoment Z j t = ∫ w, F (t,w) ∂(Z.ν : Measure _) := by
    refine scalarPathMarginal_integral d.T d.T_pos.le Z.ν t
      (fun x => |Z.density.score (t,x)|^j) ?_
    have := Z.density.score_measurable
    fun_prop
  have hf : Measurable F := by
    have := Z.density.score_measurable
    have hc : Continuous (fun z : ℝ × C(Icc (0:ℝ) d.T,ℝ) =>
        z.2 (scalarTimeClamp d.T d.T_pos.le z.1)) := by fun_prop
    unfold F
    fun_prop
  rw [funext he]
  exact (hf.stronglyMeasurable.integral_prod_right').measurable

theorem scalar_score_bands (A : Interval.Target d) {j : ℝ} (hj : 1 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ProbabilityMeasure (ℝ × ℝ), ∀ Z : ScalarRealization A μ,
      ScoreBands d.T j C (scoreMoment Z j) := by
  obtain ⟨C,hC,h⟩ := A.scalar_scores (r := j*2) (by linarith)
  have hT := d.T_pos
  have hj' := zero_le_one.trans hj
  refine ⟨√(C * (d.T^j+1)),by positivity,fun μ Z =>
    score_bands_of_pointwise hj' (by positivity) (score_measurable Z j) ?_⟩
  intro t ht
  have ht' := ht.1
  let f (x : ℝ) := |Z.density.score (t,x)|^j
  have hm : Measurable f := by
    have := Z.density.score_measurable
    unfold f
    fun_prop
  have hp : ∀ᵐ x ∂(Z.Q t : Measure ℝ), 0 ≤ f x := ae_of_all _ fun _ =>
    rpow_nonneg (abs_nonneg _) _
  obtain ⟨_,_,hi,he⟩ := h μ Z t ht
  have hi' : Integrable (fun x => f x ^ (2:ℝ)) (Z.Q t : Measure ℝ) := by
    simp only [f,← rpow_mul (abs_nonneg _)]
    exact hi
  have hf := probability_integrable_of_power f _ (by norm_num) hm.aestronglyMeasurable hp hi'
  have hu := probability_mean_power_le f _ (by norm_num) hp hf hi'
  rw [rpow_two] at hu
  simp only [f,← rpow_mul (abs_nonneg _)] at hu
  have h₁ : (scoreMoment Z j t)^2 ≤ C * (1 + (t^j)⁻¹) := by
    rw [one_div, inv_rpow ht'.le,show j*2/2=j by ring] at he
    exact hu.trans he
  rw [Real.norm_eq_abs, div_eq_mul_inv,← sqrt_sq_eq_abs]
  have h₂ : (t^(j/2))⁻¹ = √((t^j)⁻¹) := by
    rw [sqrt_inv,Real.sqrt_eq_rpow,← rpow_mul ht'.le,show j*(1/2)=j/2 by ring]
  rw [h₂,← sqrt_mul (by positivity)]
  apply sqrt_le_sqrt
  refine h₁.trans ?_
  rw [mul_assoc C,add_mul,one_mul]
  have hz : 1 ≤ d.T^j * (t^j)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr (rpow_le_rpow ht'.le ht.2 hj')
  gcongr

end
end LSV.Calibration.V5
