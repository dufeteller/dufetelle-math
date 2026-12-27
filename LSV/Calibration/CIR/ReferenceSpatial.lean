/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.ReferenceDefectBound

/-!
# A bounded second spatial derivative implies the time-score condition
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

variable {δ : ℝ}

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)


theorem floor_pos : 0 < min 1 (2/H.amax) := by
  have ha := H.amin_pos.trans_le
    ((H.bounds 0 ⟨le_rfl,d.T_pos.le⟩ 0).1.trans (H.bounds 0 ⟨le_rfl,d.T_pos.le⟩ 0).2)
  exact lt_min one_pos (by positivity)

include H q hQ in
theorem spatial_score (hs : SpatialSecond d.T d.a) :
    ∃ β : Field, Score.TimeScore d.T Q β := by
  obtain ⟨K,_,hl⟩ := slopes H hs
  let B := 1 + allowance H K / H.amin
  have hb : 1 ≤ B := le_add_of_nonneg_right (div_nonneg (allowance_pos H K).le H.amin_pos.le)
  refine time_score H q hQ (unit d.T) (B := B) (floor_pos H) fun δ hδ =>
    ⟨_,_,_,_,unit_regular H hQ hδ,?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((sections H q hQ).and hl)]
    with ⟨t,x⟩ hz
  obtain ⟨h,u,hu⟩ := hz
  have ha := H.bounds t (Ioc_subset_Icc_self h.good.1) x
  have hp := H.amin_pos.trans_le ha.1
  have hn := large_nonneg hδ q (t,x)
  have he := min_le_left (1:ℝ) (2/H.amax)
  refine ⟨mul_le_of_le_one_left (base_nonneg hδ Q _) he,?_,⟨1,he,?_⟩,
    ⟨2/d.a (t,x),(min_le_right _ _).trans (div_le_div_of_nonneg_left (by norm_num) hp ha.2),?_⟩⟩
  · rw [h.unit_parts (kernel_smooth δ) (kernel_compact hδ)]
    apply h.small_bound hδ x
    filter_upwards with y
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (size_nonneg q (t,y)) hb)
  · rw [one_mul,sub_self,abs_zero]
    exact mul_nonneg (zero_le_one.trans hb) hn
  change |second Q δ (t,x) - 2 / d.a (t,x) * rate H Q δ (t,x)| ≤ _
  rw [show second Q δ (t,x) - 2 / d.a (t,x) * rate H Q δ (t,x) =
      (d.a (t,x)*second Q δ (t,x) - 2*rate H Q δ (t,x)) / d.a (t,x) by field_simp,
    abs_div,abs_of_pos hp]
  refine (div_le_div₀ (mul_nonneg (allowance_pos H K).le hn)
    (Section.curvature_bound H h hu hδ x) H.amin_pos ha.1).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hn

end Fisher

end
end LSV.Calibration.CIR
