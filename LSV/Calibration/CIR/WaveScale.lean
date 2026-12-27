/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.WavePerturbation

/-!
# Choice of spatial frequency and amplitude at an interior time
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


structure Frequency where
  m : ℕ
  b : ℕ
  gap : b+2 ≤ m

def clock (t : ℝ) := max (t-1/2) 0

theorem clock_nonneg (t : ℝ) : 0 ≤ clock t := le_max_right _ _
theorem clock_le (ht : t ≤ 1) : clock t ≤ 1 := max_le (by linarith) zero_le_one
theorem clock_eq (ht : 1/2 < t) : clock t = t-1/2 := max_eq_left (sub_pos.mpr ht).le
theorem clock_cont : Continuous clock := by unfold clock; fun_prop

namespace Frequency
variable (F : Frequency)

def length (t : ℝ) := clock t ^ F.m
def height (t : ℝ) := F.length t * clock t^F.b
def phase (t x : ℝ) := x/F.length t + clock t/(F.length t)^2
def wave (φ : ℝ → ℝ) : Field := fun z => F.height z.1 * φ (F.phase z.1 z.2)
def Fits (s : ℝ) := (F.m:ℝ)*s ≤ F.b

theorem fits (hs : s < 1) : ∃ F : Frequency, F.Fits s := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*s/(1-s))
  have hh := (div_lt_iff₀ (sub_pos.mpr hs)).mp hn
  refine ⟨⟨n+2,n,le_rfl⟩,?_⟩
  simp only [Fits,Nat.cast_add,Nat.cast_ofNat]
  linarith

theorem two : 2 ≤ F.m := by have := F.gap; omega
theorem m_pos : 0 < F.m := by have := F.two; omega

theorem length_nonneg (t : ℝ) : 0 ≤ F.length t := pow_nonneg (clock_nonneg t) F.m
theorem length_le (ht : t ≤ 1) : F.length t ≤ 1 := pow_le_one₀ (clock_nonneg t) (clock_le ht)
theorem length_pos (ht : 1/2 < t) : 0 < F.length t :=
  pow_pos ((clock_eq ht).symm ▸ sub_pos.mpr ht : 0 < clock t) _
theorem length_zero (ht : t ≤ 1/2) : F.length t = 0 := by
  rw [length,clock,max_eq_right (sub_nonpos.mpr ht),zero_pow F.m_pos.ne']

theorem height_nonneg (t : ℝ) : 0 ≤ F.height t :=
  mul_nonneg (F.length_nonneg t) (pow_nonneg (clock_nonneg t) F.b)
theorem height_le (ht : t ≤ 1) : F.height t ≤ F.length t :=
  mul_le_of_le_one_right (F.length_nonneg _) (pow_le_one₀ (clock_nonneg _) (clock_le ht))
theorem height_cont : Continuous F.height := by unfold height length; have := clock_cont; fun_prop

theorem height_ratio (hs : F.Fits s) (ht : t ≤ 1) (hp : 0 < F.length t) :
    F.height t/F.length t ≤ (F.length t)^s := by
  have hc : 0 < clock t := lt_of_le_of_ne (clock_nonneg t) (by
    intro he
    exact hp.ne' (by rw [length,← he,zero_pow F.m_pos.ne']))
  rw [height,mul_div_cancel_left₀ _ hp.ne',length,← Real.rpow_natCast_mul hc.le,
    ← Real.rpow_natCast (clock t) F.b]
  exact rpow_le_rpow_of_exponent_ge hc (clock_le ht) hs

theorem wave_bound {φ : ℝ → ℝ} (h : ∀ x, |φ x| ≤ 1) (t x : ℝ) :
    |F.wave φ (t,x)| ≤ F.height t := by
  rw [wave,abs_mul,abs_of_nonneg (F.height_nonneg _)]
  exact mul_le_of_le_one_right (F.height_nonneg _) (h _)

theorem wave_cont {φ : ℝ → ℝ} (hc : Continuous φ) (h : ∀ x, |φ x| ≤ 1) :
    Continuous (F.wave φ) := by
  refine continuous_iff_continuousAt.mpr ?_
  rintro ⟨t,x⟩
  rcases le_or_gt t (1/2) with ht|ht
  · have hh : F.height t = 0 := by rw [height,F.length_zero ht,zero_mul]
    rw [ContinuousAt,show F.wave φ (t,x) = 0 by rw [wave,hh,zero_mul]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun z => F.wave_bound h z.1 z.2) ?_
    have he := (F.height_cont.comp (continuous_fst (Y := ℝ))).continuousAt (x := (t,x))
    change Tendsto _ _ (𝓝 (F.height t)) at he
    rw [hh] at he
    exact he
  have hl : Continuous F.length := clock_cont.pow _
  have hz := F.length_pos ht
  change ContinuousAt (fun z : Pt => F.height z.1 * φ (z.2/F.length z.1 + clock z.1 / (F.length z.1)^2)) _
  have := F.height_cont
  have := clock_cont
  fun_prop (disch := positivity)

end Frequency

end Wave
end
end LSV.Calibration.CIR
