/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveLeading

/-!
# Integrated errors of order one for the moving test family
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


theorem mass_bound (ht : t ≤ 1) (hx : |x| < 1) : |F.mass (t,x)| ≤ 2 := by
  rw [F.mass_core _ hx,abs_mul,abs_neg,abs_of_nonneg (F.height_nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((F.height_le ht).trans (F.length_le ht))).trans ?_
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (F.length_nonneg _)]
  exact (add_le_add (abs_cos_le_one _) ((mul_le_of_le_one_left (abs_nonneg _) (F.length_le ht)).trans
    (abs_sin_le_one _))).trans (by norm_num)

theorem product_lower {C : ℝ} (hc : 0 ≤ C) (hC : ∀ x, |deriv cut x| ≤ C)
    (hr : Fine r) (ht : t ∈ slab r) (hx : |x| < 1) :
    1/(9*r^2) * window r t * (cut x * cos (F.phase t x)^2) - (3*(F.m:ℝ)+2*C)/r ≤
      F.mass (t,x)*dt (F.probe r) (t,x) := by
  have ht' : t ≤ 1 := by linarith [(slab_time hr ht).2]
  have hw : window r t ∈ Icc (0:ℝ) 1 := cut_range _
  have hx' := cut_range x
  have hh := F.leading hr ht hx.le
  have hp := F.length_pos (slab_clock hr ht).1
  have hu := F.height_nonneg t
  have hr' := hr.1
  have hm := Nat.cast_nonneg (α := ℝ) F.m
  let c := cos (F.phase t x)
  let d := sin (F.phase t x)
  have he : |clock t^F.b * F.lead t x * window r t * cut x * d * c| ≤ 3*(F.m:ℝ) := by
    have := clock_nonneg t
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg this _),
      abs_of_nonneg (zero_le_one.trans hh.1),abs_of_nonneg hw.1,abs_of_nonneg hx'.1]
    have h₀ := zero_le_one.trans hh.1
    have h₁ := hw.1
    have h₂ := hx'.1
    calc
      _ ≤ 1*(3*(F.m:ℝ))*1*1*1*1 := by
        gcongr
        · exact pow_le_one₀ this (clock_le ht')
        · exact hh.2
        · exact hw.2
        · exact hx'.2
        · exact abs_sin_le_one _
        · exact abs_cos_le_one _
      _ = _ := by ring
  have hf : |F.mass (t,x)*cut x*(deriv cut (position r t)/r)*d| ≤ 2*(C/r) := by
    rw [abs_mul,abs_mul,abs_mul,abs_div,abs_of_pos hr',abs_of_nonneg hx'.1]
    calc
      _ ≤ 2*1*(C/r)*1 := by
        have := hx'.1
        gcongr
        · exact F.mass_bound ht' hx
        · exact hx'.2
        · exact hC _
        · exact abs_sin_le_one _
      _ = _ := by ring
  have hg : 1/(9*r^2) * window r t * (cut x * c^2) ≤
      F.height t / F.length t^2 * F.lead t x * window r t * cut x * c^2 := by
    rw [← mul_assoc,← one_mul (window r t),← mul_assoc,← mul_assoc]
    have := hx'.1
    have := hw.1
    gcongr
    exact (F.scale_lower hr ht).trans (le_mul_of_one_le_right (by positivity) hh.1)
  have hi : 3*(F.m:ℝ) ≤ 3*(F.m:ℝ)/r :=
    le_div_self (by positivity) hr' (by linarith [hr.2])
  rw [F.product_eq hr ht hx,add_div,mul_div_assoc (2:ℝ) C]
  unfold c d at *
  linarith only [hi,hg,(abs_le.mp he).1,(abs_le.mp hf).1]

end Frequency

end Wave
end
end LSV.Calibration.CIR
