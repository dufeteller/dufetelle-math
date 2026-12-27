/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PlanarGap

/-!
# Removing the initial strip by the mass bound
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)


theorem gap_clock (n : ℕ) (v : ℝ × ℝ) :
    Integrable (F.gap n v) (D.model P).clock := by
  have hm : Measurable (F.gap n v) := (F.gap_measurable n).comp
    (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound hm.aestronglyMeasurable 2
  filter_upwards [(D.model P).ae_clock] with t ht
  have hb := F.gap_bounds n v ⟨t,ht⟩
  exact (Real.norm_of_nonneg hb.1).trans_le hb.2

theorem gap_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ n, (∫ t, F.gap n v t ∂(D.model P).clock) < ε := by
  let δ := min D.T (ε/4)
  have hd : 0 < δ := lt_min D.pos (by positivity)
  have ht : δ ∈ Ioc 0 D.T := ⟨hd,min_le_left _ _⟩
  filter_upwards [F.gap_small_strip ht (half_pos hε)] with v hv n
  let early := (Icc 0 δ).indicator (fun _ => (2:ℝ))
  have hi' : Integrable early (D.model P).clock := (integrable_const _).indicator measurableSet_Icc
  have he : (∫ t, early t ∂(D.model P).clock) ≤ 2*δ := by
    unfold early
    rw [integral_indicator measurableSet_Icc,setIntegral_const,
      smul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hle : (D.model P).clock (Icc 0 δ) ≤ volume (Icc 0 δ) := Measure.restrict_le_self _
    exact (show (D.model P).clock.real (Icc 0 δ) ≤ volume.real (Icc 0 δ) from
      ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne hle).trans_eq
        (by rw [volume_real_Icc,sub_zero,max_eq_left hd.le])
  have hi := F.gap_clock n v
  have hj := hi.indicator (measurableSet_Icc (a := δ) (b := D.T))
  refine (integral_mono_ae hi (hi'.fun_add hj) ?_).trans_lt ?_
  · filter_upwards [(D.model P).ae_clock] with t h
    have hh := F.gap_bounds n v ⟨t,h⟩
    by_cases h' : t ≤ δ
    · rw [show early t = 2 from indicator_of_mem (show t ∈ Icc 0 δ from ⟨h.1.le,h'⟩) _]
      exact hh.2.trans (le_add_of_nonneg_right
        (indicator_nonneg (fun _ _ => integral_nonneg (fun _ => abs_nonneg _)) _))
    rw [indicator_of_mem (show t ∈ Icc δ D.T from ⟨(lt_of_not_ge h').le,h.2⟩)]
    exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => by norm_num) _)
  rw [integral_add hi' hj,integral_indicator (measurableSet_Icc (a := δ) (b := D.T)),Model.clock,
    Measure.restrict_restrict_of_subset (show Icc δ D.T ⊆ Icc 0 (D.model P).T from
      Icc_subset_Icc hd.le le_rfl)]
  have he' : (∫ t, early t ∂(D.model P).clock) ≤ ε/2 := by
    linarith [show δ ≤ ε/4 from min_le_right _ _]
  exact (add_lt_add_of_le_of_lt he' (hv n)).trans_eq (add_halves _)

end Sequence

end
end LSV.Calibration.CIR
