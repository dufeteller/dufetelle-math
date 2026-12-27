/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.BergomiPotential
import LSV.Calibration.V5.BergomiDirections

/-!
# Relative powers and the entropy cost for a single exponential kernel
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]

open LSV.Interval.Corollaries
namespace Bergomi

variable (H : Inputs) {t x y z l : ℝ}


def endpoint (l : ℝ) := l/(2*H.γ)

theorem endpoint_one (hl : 2*H.γ < l) : 1 < endpoint H l := by
  have := H.hg
  rw [endpoint,lt_div_iff₀ (by positivity)]
  simpa

theorem ratio_power {β : ℝ} (hb : 1 < β) (hu : β < endpoint H l)
    (ht : t ∈ Icc 0 H.T) (x y z : ℝ) :
    (data H).ratio (t,x,y) z ^ β ≤ U l y + U l z := by
  have hg := H.hg
  have hp := zero_lt_one.trans hb
  have hm := (lt_div_iff₀ (by positivity : 0 < 2*H.γ)).mp hu
  have hl : 0 < l := lt_trans (by positivity) hm
  rw [ratio H ht,← exp_mul]
  have h : (H.γ*y-H.γ*z)*β ≤ max |l*y| |l*z| := by
    rw [abs_mul,abs_mul,abs_of_pos hl]
    rcases le_total |z| |y| with he|he
    · refine le_max_of_le_left ?_
      nlinarith only [mul_le_mul_of_nonneg_right hm.le (abs_nonneg y),
        mul_le_mul_of_nonneg_left (le_abs_self y) (mul_pos hg hp).le,
        mul_le_mul_of_nonneg_left ((neg_le_abs z).trans he) (mul_pos hg hp).le]
    refine le_max_of_le_right ?_
    nlinarith only [mul_le_mul_of_nonneg_right hm.le (abs_nonneg z),
      mul_le_mul_of_nonneg_left ((le_abs_self y).trans he) (mul_pos hg hp).le,
      mul_le_mul_of_nonneg_left (neg_le_abs z) (mul_pos hg hp).le]
  refine (exp_le_exp.mpr h).trans ?_
  rcases max_choice |l*y| |l*z| with hh|hh <;> rw [hh] <;>
    linarith [controls l y,controls l z,lower l y,lower l z]

def gap := 1-|H.ρ|

theorem gap_pos : 0 < gap H := sub_pos.mpr H.hr

theorem powers {β : ℝ} (hb : 1 < β) (hu : β < endpoint H l) :
    ∃ B : ℝ, 0 < B ∧ ∀ w ∈ (data H).domain, ∀ z ∈ (data H).I,
      ((data H).gap w * (data H).eta w^2)^(-β) +
        ((data H).ratio w z / (data H).gap (w.1,w.2.1,z))^β ≤
          B*(U l w.2.2 + U l z) := by
  have hg := gap_pos H
  refine ⟨2*(gap H)^(-β),by positivity,?_⟩
  rintro ⟨t,x,y⟩ ht z _
  change (gap H * 1^2)^(-β) + ((data H).ratio (t,x,y) z / gap H)^β ≤
    _*(U l y + U l z)
  have hr : 0 ≤ (data H).ratio (t,x,y) z := by rw [ratio H ht.1]; positivity
  rw [one_pow,mul_one,div_rpow hr hg.le,rpow_neg hg.le,div_eq_mul_inv]
  have hm := ratio_power H hb hu ht.1 x y z
  have hp : 0 ≤ ((gap H)^β)⁻¹ := by positivity
  linarith only [mul_le_mul_of_nonneg_right hm hp,
    mul_le_mul_of_nonneg_right (show 1 ≤ U l y + U l z by linarith [lower l y,lower l z]) hp]

def fee (l : ℝ) := H.κ^2/(l^2/2)

theorem drift_square (hl : 0 < l) (y : ℝ) :
    (-H.κ*y)^2 ≤ fee H l * U l y := by
  rw [mul_pow,neg_sq,fee,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (square l y) (sq_nonneg H.κ)]

theorem growth {h : ℝ} (hu : h ≤ 2) (hl : 0 < l) (y : ℝ) :
    (|-H.κ*y| + (1:ℝ)^2)^h ≤ (2*fee H l+2)*U l y := by
  rw [one_pow]
  refine (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (abs_nonneg _)) hu).trans ?_
  rw [rpow_two]
  have ha := sq_nonneg (|-H.κ*y|-1)
  rw [sub_sq,sq_abs] at ha
  rw [add_sq,sq_abs]
  linarith only [ha,drift_square H hl y,lower l y]

end Bergomi


end
end LSV.Calibration.V5
