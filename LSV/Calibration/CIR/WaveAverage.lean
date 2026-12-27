/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveProbe

/-!
# A uniform lower bound for the squared price oscillation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (Elliptic PriceEquation SliceLaw)
open V5.Parabolic (Field Pt)
open scoped ContDiff
namespace Wave
variable {x y t s a b c r u : ℝ} {f g : Field}

namespace Frequency
variable (F : Frequency)


def primitiveCos (t x : ℝ) := x/2 + F.length t/4*sin (2*F.phase t x)
def middle := Icc (-1/2:ℝ) (1/2)

theorem primitive_cos (hp : 0 < F.length t) (x : ℝ) :
    HasDerivAt (F.primitiveCos t) (cos (F.phase t x)^2) x := by
  have hh := ((hasDerivAt_id' x).div_const 2).add
    ((((F.phase_x t x).const_mul 2).sin).const_mul (F.length t/4))
  convert hh using 1 <;> try rfl
  rw [Real.cos_two_mul]
  field_simp
  ring

theorem middle_average (hp : 0 < F.length t) (hl : F.length t ≤ 1/2) :
    1/4 ≤ ∫ x in middle, cos (F.phase t x)^2 := by
  have hi : Continuous (fun x => cos (F.phase t x)^2) :=
    (continuous_cos.comp (continuous_iff_continuousAt.mpr fun x =>
      (F.phase_x t x).continuousAt)).pow _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1/2:ℝ)) (b := 1/2) (fun x _ => F.primitive_cos hp x) (hi.intervalIntegrable _ _)
  rw [middle,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num :
    (-1/2:ℝ) ≤ 1/2),he]
  unfold primitiveCos
  nlinarith [neg_one_le_sin (2*F.phase t (1/2)),sin_le_one (2*F.phase t (-1/2))]

theorem average (hr : Fine r) (ht : t ∈ slab r) :
    1/4 ≤ ∫ x in prices, cut x * cos (F.phase t x)^2 := by
  obtain ⟨hu,hp,_,hv⟩ := slab_clock hr ht
  have hl : F.length t ≤ 1/2 :=
    (pow_le_pow_of_le_one hp.le (by linarith : clock t ≤ 1) F.m_pos).trans
      (by rw [pow_one]; linarith)
  have hc : Continuous (fun x => cut x * cos (F.phase t x)^2) :=
    cut_smooth.continuous.mul ((continuous_cos.comp (continuous_iff_continuousAt.mpr
      fun x => (F.phase_x t x).continuousAt)).pow 2)
  have hm : middle ⊆ prices := Icc_subset_Icc (by norm_num) (by norm_num)
  refine (F.middle_average (F.length_pos hu) hl).trans (le_trans (le_of_eq ?_)
    (setIntegral_mono_set (hc.continuousOn.integrableOn_compact
      (show IsCompact prices from isCompact_Icc)) (ae_of_all _ fun x =>
      mul_nonneg (cut_range x).1 (sq_nonneg _)) (ae_of_all _ fun _ hx => hm hx)))
  refine setIntegral_congr_fun isCompact_Icc.measurableSet fun x hx => ?_
  rw [cut_one (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩),one_mul]

end Frequency

end Wave
end
end LSV.Calibration.CIR
