/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorFirst

/-!
# Uniform integrability of first moments via the affine Laplace remainder
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Transition
variable {ν c d C s r y z : ℝ} {μ η : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
  (H : Transition ν c d μ η)


def largePart (r : ℝ) : ℝ → ℝ := (Ioi r).indicator id

theorem largePart_meas (r : ℝ) : Measurable (largePart r) :=
  measurable_id.indicator measurableSet_Ioi

omit [IsProbabilityMeasure μ] in
theorem largePart_int (r : ℝ) (hi : Integrable (fun y => y) μ) :
    Integrable (largePart r) μ := hi.indicator measurableSet_Ioi

def remainder (ν C s y : ℝ) := (ν*C+y)*(1-1/(1+(C+(ν*C+y))*s))

theorem rem_range (hn : 0 < ν) (hc : 0 < C) (hs : 0 < s) (hy : 0 ≤ y) :
    remainder ν C s y ∈ Icc 0 (ν*C+y) := by
  have ha : 1 ≤ 1+(C+(ν*C+y))*s := le_add_of_nonneg_right (by positivity)
  have he : 1/(1+(C+(ν*C+y))*s) ≤ 1 := (div_le_one (by positivity)).mpr ha
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr he),
    mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))⟩

theorem rem_mono (hn : 0 < ν) (hc : 0 < c) (hs : 0 < s) (hy : 0 ≤ y)
    (hC : c ≤ C) (hz : y ≤ z) : remainder ν c s y ≤ remainder ν C s z := by
  have h := add_le_add (mul_le_mul_of_nonneg_left hC hn.le) hz
  have hu : 1 ≤ 1+(c+(ν*c+y))*s := le_add_of_nonneg_right (by positivity)
  refine mul_le_mul h (sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans_le hu)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add hC h) hs.le))) _)
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr hu)) ?_
  exact le_trans (by positivity) h

theorem rem_int (hn : 0 < ν) (hc : 0 < C) (hs : 0 < s)
    (hy : ∀ᵐ y ∂μ, 0 ≤ y) (hi : Integrable (fun y => y) μ) :
    Integrable (remainder ν C s) μ := by
  refine ((integrable_const (ν*C)).add hi).mono' (by unfold remainder; fun_prop) ?_
  filter_upwards [hy] with y h
  obtain ⟨hl,hu⟩ := rem_range hn hc hs h
  rw [Real.norm_of_nonneg hl]
  exact hu

theorem rem_limit (hn : 0 < ν) (hc : 0 < C)
    (hy : ∀ᵐ y ∂μ, 0 ≤ y) (hi : Integrable (fun y => y) μ) :
    Tendsto (fun s => ∫ y, remainder ν C s y ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hs : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  suffices h : Tendsto (fun s => ∫ y, remainder ν C s y ∂μ) (𝓝[>] 0)
      (𝓝 (∫ _ : ℝ, (0:ℝ) ∂μ)) by simpa using h
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ν*C+y)
    (hs.mono fun _ h => (rem_int hn hc h hy hi).aestronglyMeasurable) ?_
    ((integrable_const _).add hi) ?_
  · filter_upwards [hs] with s h
    filter_upwards [hy] with y h'
    obtain ⟨hl,hu⟩ := rem_range hn hc h h'
    rw [Real.norm_of_nonneg hl]
    exact hu
  refine ae_of_all _ fun y => ?_
  have h : ContinuousAt (fun s => remainder ν C s y) 0 := by
    unfold remainder
    fun_prop (disch := norm_num)
  simpa [remainder] using h.continuousWithinAt (s := Ioi 0) |>.tendsto


end Transition

end
end LSV.Calibration.CIR
