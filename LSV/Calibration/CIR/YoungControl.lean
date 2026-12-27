/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungDefect

/-!
# Control of the loss probes by the unconditional factor tails
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

namespace Step
variable (V : Step D P μ n)


open Young (draw)
open Sample (defect)

theorem graph_int : Integrable (fun z => (V.sample z).mean) (base D P μ) :=
  V.mean_int.congr (V.graph_ae.mono fun _ hz => hz.2.symm)

theorem tail_integral (hr : 0 ≤ r) :
    Integrable (fun z => ∫ y, largePart r y ∂draw (V.sample z)) (base D P μ) := by
  have hm := (Transition.largePart_meas r).stronglyMeasurable.integral_kernel (κ := draw)
  refine V.graph_int.mono (hm.comp_measurable V.sample_meas).aestronglyMeasurable ?_
  refine ae_of_all _ fun z => ?_
  have hi : Integrable (fun y => y) (draw (V.sample z)) := (V.admissible z).2.1
  have h := Transition.largePart_int r hi
  have hn : 0 ≤ᵐ[draw (V.sample z)] largePart r := by
    refine ae_of_all _ fun y => ?_
    by_cases h : y ∈ Ioi r
    · simpa only [Pi.zero_apply,largePart,indicator_of_mem h,id_eq] using
        hr.trans (show r < y from h).le
    simp [largePart,h]
  change ‖∫ y, largePart r y ∂draw (V.sample z)‖ ≤ ‖(V.sample z).mean‖
  rw [Real.norm_of_nonneg (integral_nonneg_of_ae hn),
    Real.norm_of_nonneg (V.sample z).nonnegative,Sample.mean,(V.admissible z).2.2]
  apply integral_mono_ae h hi
  filter_upwards [(V.admissible z).1] with y hy
  by_cases h : y ∈ Ioi r <;> simp [largePart,h,hy.le]

theorem defect_le (hr : 0 ≤ r) (z : ℝ × ℝ) :
    defect r hr (V.sample z) ≤ ∫ y, largePart r y ∂draw (V.sample z) := by
  let a := V.sample z
  have h := V.admissible z
  have hi : Integrable (fun y => y) (draw a) := h.2.1
  refine (min_le_left (a.mean - truncated r hr a.law) 1).trans ?_
  have he : a.mean = ∫ y, y ∂draw a := h.2.2
  erw [he,truncated,← integral_sub hi ((boundedSize r hr).integrable _)]
  refine integral_mono (hi.sub ((boundedSize r hr).integrable _)) (Transition.largePart_int r hi)
    (fun y => ?_)
  change y - min |y| r ≤ largePart r y
  by_cases hy : y ∈ Ioi r
  · rw [largePart,indicator_of_mem hy,id_eq]
    exact sub_le_self _ (le_min (abs_nonneg _) hr)
  rw [largePart,indicator_of_notMem hy]
  exact sub_nonpos.mpr (le_min (le_abs_self _) (le_of_not_gt hy))

theorem defect_control (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hr : 0 ≤ r) (h : ∀ t ∈ Icc 0 D.T, (∫ y, largePart r y ∂V.factor t) ≤ C) :
    (∫ z, defect r hr (V.sample z) ∂base D P μ) ≤ D.T*C := by
  have hi : Integrable (fun z => defect r hr (V.sample z)) (base D P μ) :=
    Integrable.of_bound ((defect r hr).continuous.measurable.comp V.sample_meas).aestronglyMeasurable
      _ (ae_of_all _ fun _ => (defect r hr).norm_coe_le_norm _)
  obtain ⟨hg,hh⟩ := V.cylinder_tail hy hr h
  simp_rw [mul_comm (largePart r _) _] at hg hh
  refine (integral_mono hi (V.tail_integral hr) (V.defect_le hr)).trans ?_
  exact (V.price_transfer (f := fun z => largePart r z.2) hg).le.trans hh

end Step

end FirstMoment

end
end LSV.Calibration.CIR
