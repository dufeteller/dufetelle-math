/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MorreyIteration

/-!
# Normalization by the parabolic dimension in one spatial variable
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}


def exponent (s : ℝ) := 3/(1-s)

theorem exponent_pos (hs : s ∈ Ico (1/2:ℝ) 1) : 1 ≤ exponent s := by
  rw [exponent,le_div_iff₀ (by linarith [hs.2])]
  linarith [hs.1]

variable {B : ℝ}

theorem scaled_power (hs : s ∈ Ico (1/2:ℝ) 1) (hh : 0 < h) (hb : 0 < B) (v : ℝ) :
    h*|v| ≤ B*h^s*(1+h^3*|v|^exponent s/B^exponent s) := by
  let z := h^(1-s)*|v|/B
  have hn : 0 ≤ z := by unfold z; positivity
  have hu : z ≤ 1 + z^exponent s := by
    rcases le_total z 1 with hz|hz
    · exact hz.trans (le_add_of_nonneg_right (by positivity))
    exact le_add_of_nonneg_left zero_le_one |>.trans' (by
      simpa using rpow_le_rpow_of_exponent_le hz (exponent_pos hs))
  have he : z ^ exponent s = h^3*|v|^exponent s/B^exponent s := by
    unfold z
    rw [div_rpow (by positivity) hb.le,mul_rpow (by positivity) (abs_nonneg _),
      ← rpow_mul hh.le,show (1-s)*exponent s = (3:ℝ) by
        unfold exponent
        exact mul_div_cancel₀ _ (by linarith [hs.2] : 1-s ≠ 0)]
    norm_num
  rw [← he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu (by positivity))
  unfold z
  rw [rpow_sub hh,rpow_one]
  field_simp

theorem cell_volume (hh : 0 < h) (he : y-x = h) :
    volume.real (cell h x y) = h^3 := by
  change (volume.prod volume).real (Icc (-(h^2)) 0 ×ˢ Icc x y) = _
  rw [measureReal_prod_prod,Real.volume_real_Icc,Real.volume_real_Icc,
    he,max_eq_left hh.le,max_eq_left (by nlinarith : 0 ≤ 0- -(h^2))]
  ring

theorem cell_subset (hx : x ∈ space (1/8)) (hy : y ∈ space (1/8))
    (hh : 0 < h) (he : y-x = h) :
    cell h x y ⊆ cylinder (1/4) := by
  have ht : h ≤ 1/4 := by linarith [hx.1,hy.2]
  exact prod_mono (Icc_subset_Icc_left (by nlinarith))
    (Icc_subset_Icc (by linarith [hx.1]) (by linarith [hy.2]))

theorem cell_finite (h x y : ℝ) : IsFiniteMeasure (volume.restrict (cell h x y)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩

end Morrey

end
end LSV.Calibration.CIR
