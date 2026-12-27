/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Weighted

/-!
# Simultaneous Lyapunov control at zero and infinity for the weighted approximation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Weighted
variable (P : Parameters) {α b y : ℝ}

def R (α b y : ℝ) := y^(-α) + y^b

def budget (α b : ℝ) := b*P.κ*P.θ + P.σ^2/2*b*(b-1) + (1-α)*P.κ

theorem upper (hα : 0 < α) (ha : α < 1) (hb : 2 ≤ b) (hy : 0 < y) :
    P.generator y (first α b y) (second α b y) ≤
      (budget P α b - b*P.κ*y)*(1+y)^(b-1) - edge P α*y^(-α) := by
  have hk := P.hk
  have hp : 0 < 1+y := by positivity
  have hb' : 1 ≤ b-1 := by linarith
  have hu : y^(1-α) ≤ (1+y)^(b-1) :=
    (rpow_le_rpow hy.le (by linarith : y ≤ 1+y) (by linarith : 0 ≤ 1-α)).trans
      (rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hv : y*(1+y)^(b-1-1) ≤ (1+y)^(b-1) := by
    rw [rpow_sub_one hp.ne' (b-1),← mul_div_assoc,div_le_iff₀ hp]
    rw [mul_comm _ (1+y)]
    exact mul_le_mul_of_nonneg_right (by linarith : y ≤ 1+y) (by positivity)
  have hc : 0 ≤ P.σ^2/2*b*(b-1) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
  rw [split P α b hy,Parameters.generator,Parameters.drift,budget]
  linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg (sub_nonneg.mpr ha.le) hk.le),
    mul_le_mul_of_nonneg_left hv hc]

private theorem far {d : ℝ} (hd : 0 < d) (B : ℝ) (hb : 2 ≤ b) :
    ∃ C : ℝ, ∀ y > 0, (B-d*y)*(1+y)^(b-1) ≤ C-d/2*y^b := by
  let L := 2*|B|/d
  have hL : 0 ≤ L := by unfold L; positivity
  have hb' : 0 ≤ b-1 := by linarith
  refine ⟨|B| *(1+L)^(b-1),fun y hy => ?_⟩
  have he : y^b ≤ y*(1+y)^(b-1) := by
    have hu := mul_le_mul_of_nonneg_left
      (rpow_le_rpow hy.le (by linarith : y ≤ 1+y) hb') hy.le
    rwa [rpow_sub_one hy.ne' b,mul_div_cancel₀ _ hy.ne'] at hu
  have hh : (B-d/2*y)*(1+y)^(b-1) ≤ |B| *(1+L)^(b-1) := by
    rcases le_total y L with h|h
    · exact mul_le_mul (by linarith [le_abs_self B,mul_pos hd hy])
        (rpow_le_rpow (by positivity) (by linarith) hb') (by positivity) (by positivity)
    have hg : 2*|B| ≤ y*d := (div_le_iff₀ hd).mp h
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith [le_abs_self B])
      (by positivity : 0 ≤ (1+y)^(b-1))).trans (by positivity)
  linarith only [hh,mul_le_mul_of_nonneg_left he hd.le]

theorem lyapunov (hα : 0 < α) (ha : α < min P.ν 1) (hb : 2 ≤ b) :
    ∃ C c : ℝ, 0 < c ∧ ∀ y > 0,
      P.generator y (first α b y) (second α b y) ≤ C - c*R α b y := by
  have hd := mul_pos (by linarith : 0 < b) P.hk
  obtain ⟨C,hC⟩ := far hd (budget P α b) hb
  let c := min (edge P α) (b*P.κ/2)
  refine ⟨C,c,lt_min (edge_pos P ha) (half_pos hd),fun y hy => ?_⟩
  have h₁ : c*y^(-α) ≤ edge P α*y^(-α) := mul_le_mul_of_nonneg_right
    (min_le_left _ _) (by positivity)
  have h₂ : c*y^b ≤ b*P.κ/2*y^b := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  unfold R
  linarith only [upper P hα (lt_min_iff.mp ha).2 hb hy,hC y hy,h₁,h₂]

end Weighted

end
end LSV.Calibration.CIR
