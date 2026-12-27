/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WaveScale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Uniform Hölder estimate on spatial derivatives despite increasing frequency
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


def slope (ψ : ℝ → ℝ) : Field := fun z => F.height z.1/F.length z.1 * ψ (F.phase z.1 z.2)

theorem slope_bound {ψ : ℝ → ℝ} (h : ∀ x, |ψ x| ≤ 1) (ht : t ≤ 1) (x : ℝ) :
    |F.slope ψ (t,x)| ≤ 1 := by
  have hp := F.height_nonneg t
  have hr := F.length_nonneg t
  rw [slope,abs_mul,abs_of_nonneg (div_nonneg hp hr)]
  refine (mul_le_of_le_one_right (div_nonneg hp hr) (h _)).trans ?_
  exact div_le_one_of_le₀ (F.height_le ht) hr

theorem interpolate (hs : s ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hb : 0 < b)
    (hu' : u ≤ b^s) (hc : 0 ≤ c) (hc' : c ≤ 2) (hd : c ≤ a/b) :
    u*c ≤ 2*a^s := by
  rcases le_total a b with h|h
  · have hh : a/b ≤ (a/b)^s := by
      by_cases hz : a = 0
      · rw [hz,zero_div]; positivity
      simpa only [Real.rpow_one] using rpow_le_rpow_of_exponent_ge
        (div_pos (ha.lt_of_ne (Ne.symm hz)) hb) ((div_le_one hb).mpr h) hs.2
    refine (mul_le_mul hu' (hd.trans hh) hc (by positivity)).trans ?_
    rw [← Real.mul_rpow hb.le (div_nonneg ha hb.le),mul_div_cancel₀ _ hb.ne']
    exact le_mul_of_one_le_left (by positivity) one_le_two
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul (hu'.trans (rpow_le_rpow hb.le h hs.1)) hc' hc (by positivity)

theorem slope_modulus (hs : s ∈ Icc (0:ℝ) 1) (hd : F.Fits s)
    {ψ : ℝ → ℝ} (h : ∀ x, |ψ x| ≤ 1) (hl : ∀ x y, |ψ x-ψ y| ≤ |x-y|) :
    Modulus s (F.slope ψ) := by
  refine ⟨⟨1,one_pos.le,fun t ht x => F.slope_bound h ht.2 x⟩,2,by norm_num,?_⟩
  intro t ht x y
  rcases le_or_gt t (1/2) with ht'|ht'
  · simp only [slope,F.length_zero ht',div_zero,zero_mul,sub_self,abs_zero]
    positivity
  have hp := F.length_pos ht'
  have hu := div_nonneg (F.height_nonneg t) hp.le
  rw [slope,slope,← mul_sub,abs_mul,abs_of_nonneg hu]
  refine interpolate hs (abs_nonneg _) hp (F.height_ratio hd ht.2 hp) (abs_nonneg _) ?_ ?_
  · exact (abs_sub _ _).trans ((add_le_add (h _) (h _)).trans (by norm_num))
  refine (hl _ _).trans_eq ?_
  rw [phase,phase,add_sub_add_right_eq_sub,← sub_div,abs_div,abs_of_pos hp]

theorem wave_regular (hs : s ∈ Icc (0:ℝ) 1) (hd : F.Fits s) {φ ψ : ℝ → ℝ}
    (hu : ∀ x, |φ x| ≤ 1) (h : ∀ x, |ψ x| ≤ 1) (hl : ∀ x y, |ψ x-ψ y| ≤ |x-y|)
    (hφ : ∀ x, HasDerivAt φ (ψ x) x) : Regular s (F.wave φ) := by
  refine regular hs ⟨1,one_pos.le,fun t ht x =>
    (F.wave_bound hu t x).trans ((F.height_le ht.2).trans (F.length_le ht.2))⟩
      ?_ (F.slope_modulus hs hd h hl)
  intro t _ x
  have hp : HasDerivAt (F.phase t) (1/F.length t) x :=
    ((hasDerivAt_id' x).div_const _).add_const _
  have hh := ((hφ (F.phase t x)).comp x hp).const_mul (F.height t)
  rw [show F.height t*(ψ (F.phase t x)*(1/F.length t)) = F.slope ψ (t,x)
    by unfold slope; ring] at hh
  exact hh

theorem sine (hs : s ∈ Icc (0:ℝ) 1) (hd : F.Fits s) : Regular s (F.wave sin) :=
  F.wave_regular hs hd abs_sin_le_one abs_cos_le_one abs_cos_sub_cos_le hasDerivAt_sin

theorem cosine (hs : s ∈ Icc (0:ℝ) 1) (hd : F.Fits s) : Regular s (F.wave cos) :=
  F.wave_regular hs hd abs_cos_le_one (ψ := fun x => -sin x)
    (by simpa only [abs_neg] using abs_sin_le_one)
    (fun x y => by rw [neg_sub_neg,abs_sub_comm (sin y)]; exact abs_sin_sub_sin_le _ _) hasDerivAt_cos

end Frequency

end Wave
end
end LSV.Calibration.CIR
