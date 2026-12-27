/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ScalarAverages

/-!
# First and fourth moments of the score in the scalar occupation measure
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}


variable (H : V5.Target d) (q : PriceDensity d.T Q)
  (hQ : V5.PriceEquation d.a d.T Q)

theorem ae_time (T : ℝ) (hQ : Continuous Q) :
    ∀ᵐ z ∂occupation T Q hQ, z.1 ∈ Ioc 0 T := by
  refine Measure.ae_compProd_of_ae_ae
    (measurableSet_Ioc.preimage measurable_fst) ?_
  filter_upwards [show ∀ᵐ t ∂times T, t ∈ Ioc 0 T from ae_restrict_mem measurableSet_Ioc]
    with t ht using ae_of_all _ fun _ => ht

include H in
theorem score_integrable {j b : ℝ} (hj : 1 ≤ j) (hb : 0 ≤ b) (ha : 0 < b+(1-j/2)) :
    Integrable (fun z => z.1^b*|q.score z|^j) (occupation d.T Q hQ.1) := by
  obtain ⟨C,_,hh⟩ := H.elliptic.scores d.T_pos hj
  obtain ⟨hl,hu⟩ := hh hQ q
  have hm : Measurable (fun z => z.1^b*|q.score z|^j) := (measurable_fst.pow_const b).mul
    ((continuous_abs.measurable.comp q.score_measurable).pow_const j)
  refine (Measure.integrable_compProd_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_mono (Measure.restrict_mono_set _ Ioc_subset_Icc_self) hu] with t ht
    exact ht.2.const_mul _
  refine (powers hl d.T_pos hb ha).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  change t^b*V5.scorePower q j t =
    ∫ x, ‖t^b*|q.score (t,x)|^j‖ ∂(Q t : Measure ℝ)
  rw [V5.scorePower,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => (Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (abs_nonneg _) _))).symm)

include H in
theorem first_moment : Integrable q.score (occupation d.T Q hQ.1) := by
  have hi := score_integrable H q hQ (j := 1) (b := 0) le_rfl le_rfl (by norm_num)
  simp only [rpow_zero,rpow_one,one_mul] at hi
  exact hi.mono' q.score_measurable.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl)

def source (q : PriceDensity T Q) (z : ℝ × ℝ) := 1+q.score z^4

theorem source_measurable (q : PriceDensity T Q) : Measurable (source q) :=
  measurable_const.add (q.score_measurable.pow_const 4)

include H in
theorem fourth_moment :
    Integrable (fun z => z.1^2 * source q z) (occupation d.T Q hQ.1) := by
  have hi := score_integrable H q hQ (j := 4) (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have hc : Integrable (fun z : ℝ × ℝ => z.1^2) (occupation d.T Q hQ.1) := by
    refine (integrable_const (d.T^2)).mono' (measurable_fst.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_time d.T hQ.1] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hz.1.le hz.2 _
  refine (hc.add hi).congr (ae_of_all _ fun z => ?_)
  dsimp only [Pi.add_apply,source]
  rw [rpow_two,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,rpow_natCast,
    Even.pow_abs (by decide : Even 4)]
  ring

end Fisher

end
end LSV.Calibration.CIR
