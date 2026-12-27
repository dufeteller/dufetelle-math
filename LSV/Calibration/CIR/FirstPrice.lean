/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FirstRemainder

/-!
# A first-moment tail bound uniform up to the initial time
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


theorem largePart_start (hn : 0 < ν) (hc : 0 < C) (hs : 0 < s) (hy : 0 ≤ y)
    (hr : 2/s ≤ r) : largePart r y ≤ 2*remainder ν C s y := by
  by_cases h : y ∈ Ioi r
  · rw [largePart,indicator_of_mem h,id_eq]
    have he := (div_le_iff₀ hs).mp (hr.trans (le_of_lt h))
    have hb : 1/(1+(C+(ν*C+y))*s) ≤ 1/2 := by
      apply one_div_le_one_div_of_le two_pos
      nlinarith only [he,show 0 ≤ (C+ν*C)*s by positivity]
    unfold remainder
    nlinarith only [mul_nonneg hn.le hc.le,
      mul_le_mul_of_nonneg_left hb (show 0 ≤ ν*C+y by positivity)]
  rw [largePart,indicator_of_notMem h]
  exact mul_nonneg two_pos.le (rem_range hn hc hs hy).1

theorem largePart_secant (hs : 0 < s) (hy : 0 ≤ y) (hr : 2/s ≤ r) :
    largePart r y ≤ 2*(y-secant s y) := by
  by_cases h : y ∈ Ioi r
  · rw [largePart,indicator_of_mem h,id_eq]
    have ht : secant s y ≤ 1/s := div_le_div_of_nonneg_right
      (sub_le_self _ (exp_pos _).le) hs.le
    have := hr.trans (show r ≤ y from le_of_lt h)
    linarith [show (2:ℝ)/s=2*(1/s) by ring]
  rw [largePart,indicator_of_notMem h]
  exact mul_nonneg two_pos.le (sub_nonneg.mpr (secant_range hs hy).2)

theorem affine_error (hn : 0 < ν) (hc : 0 < c) (hd : 0 < d) (hs : 0 < s)
    (hy : 0 ≤ y) (hC : c ≤ C) (hd' : d ≤ 1) :
    ν*c+y*d-affineSecant ν c d s y ≤ remainder ν C s y := by
  refine le_trans ?_ (rem_mono hn hc hs (mul_nonneg hy hd.le) hC (mul_le_of_le_one_right hy hd'))
  rw [remainder,mul_sub,mul_one,mul_one_div]
  exact sub_le_sub_left (affine_range hc hd hn hs hy).1 _

include H in
theorem largePart_bound (hC : c ≤ C) (hd : d ≤ 1) (hs : 0 < s)
    (hi : Integrable (fun y => y) μ) (hr : 2/s ≤ r) :
    (∫ y, largePart r y ∂η) ≤ 2 * ∫ y, remainder ν C s y ∂μ := by
  obtain ⟨hl,he⟩ := H.first_exact hi
  obtain ⟨hj,hk,hf⟩ := H.secant_identity hs
  have hh : (∫ y, largePart r y ∂η) ≤ ∫ y, 2*(y-secant s y) ∂η :=
    integral_mono_ae (largePart_int _ hl) ((hl.sub hj).const_mul 2)
      (H.nonnegative.mono fun _ hy => largePart_secant hs hy hr)
  have hu : Integrable (fun y => ν*c+y*d) μ := (integrable_const _).fun_add (hi.mul_const d)
  have hv := integral_mono_ae (hu.sub hk)
    (rem_int H.shape (H.scale.trans_le hC) hs H.start hi)
    (H.start.mono fun _ hy => affine_error H.shape H.scale H.decay hs hy hC hd)
  rw [integral_const_mul,integral_sub hl hj,he,hf] at hh
  erw [integral_sub hu hk,integral_add (integrable_const _) (hi.mul_const _),
    integral_const,probReal_univ,one_smul,integral_mul_const] at hv
  exact hh.trans (mul_le_mul_of_nonneg_left hv two_pos.le)


end Transition

end
end LSV.Calibration.CIR
