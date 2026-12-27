/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The inverse-moment range and generator estimates of the positive
factor profile in Proposition 15.5. -/

open Set

set_option autoImplicit false

namespace LSV

/-- The gap in the positive-profile hypothesis lets one choose a primitive
inverse moment of order strictly greater than one. -/
theorem exists_positive_profile_inverse_variance_exponent
    {ν γ ω : ℝ} (hγ : 0 ≤ γ) (hω : 0 ≤ ω) (hν : max 1 (γ+ω) < ν) :
    ∃ β : ℝ, 1 < β ∧ β * γ < ν := by
  have hn : 1 < ν := (le_max_left _ _).trans_lt hν
  have hg : γ < ν := (le_add_of_nonneg_right hω).trans_lt ((le_max_right _ _).trans_lt hν)
  by_cases hz : γ = 0
  · exact ⟨2,by norm_num,by simpa only [hz,mul_zero] using zero_lt_one.trans hn⟩
  have hp : 0 < γ := lt_of_le_of_ne hγ (Ne.symm hz)
  have hr : 1 < ν / γ := (lt_div_iff₀ hp).2 (by simpa using hg)
  refine ⟨(1 + ν / γ) / 2, by linarith, (lt_div_iff₀ hp).1 ?_⟩
  linarith

/-- The strict root regularity interval in Proposition 15.5 is nonempty
under its original threshold. -/
theorem positive_profile_root_exponent_range_nonempty
    {ν γ ω : ℝ} (hν : max 1 (γ+ω) < ν) :
    1 < 2 * ν / (ν + max 1 (γ+ω)) := by
  have hg : 1 ≤ max 1 (γ+ω) := le_max_left _ _
  apply (lt_div_iff₀ (by linarith : 0 < ν + max 1 (γ+ω))).2
  linarith

/-- The lower variance envelope in (P3) gives exactly the polynomial and
negative moments used for the scalar inverse-variance input. -/
theorem positive_profile_inverse_variance_bound
    {y v cv γ m β : ℝ} (hy : 0 < y) (hcv : 0 < cv)
    (hγ : 0 ≤ γ) (hm : 0 ≤ m) (hβ : 0 < β)
    (hv : (cv * min 1 (y ^ γ)) / ((1+y)^m) ≤ v) :
    (v⁻¹)^β ≤ (cv⁻¹ * (2:ℝ)^m)^β * (1 + y^(β*m) + y^(-β*γ)) := by
  have hmin : 0 < min 1 (y^γ) := lt_min zero_lt_one (Real.rpow_pos_of_pos hy _)
  have hdiv : 0 < (cv * min 1 (y^γ)) / ((1+y)^m) := by
    exact div_pos (mul_pos hcv hmin) (Real.rpow_pos_of_pos (by linarith) _)
  have hInv := inv_anti₀ hdiv hv
  rw [inv_div, div_eq_mul_inv, mul_inv_rev] at hInv
  let C := (cv⁻¹ * (2:ℝ)^m)^β
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hv₀ := hdiv.trans_le hv
  rcases le_total y 1 with h | h
  · have hyγ : y^γ ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hy.le h hγ
    rw [min_eq_right hyγ] at hInv
    have hpow : (1+y)^m ≤ (2:ℝ)^m := Real.rpow_le_rpow (by linarith) (by linarith) hm
    have hI : v⁻¹ ≤ (cv⁻¹ * (2:ℝ)^m) * (y^γ)⁻¹ := calc
      _ ≤ _ := hInv
      _ ≤ (2:ℝ)^m * ((y^γ)⁻¹ * cv⁻¹) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = _ := by ring
    have he := Real.rpow_le_rpow (inv_nonneg.mpr hv₀.le) hI hβ.le
    rw [Real.mul_rpow (by positivity : 0 ≤ cv⁻¹ * (2:ℝ)^m)
      (by positivity : 0 ≤ (y^γ)⁻¹), ← Real.rpow_neg hy.le, ← Real.rpow_mul hy.le] at he
    have hpow' : 0 ≤ y^(β*m) := Real.rpow_nonneg hy.le _
    exact he.trans (mul_le_mul_of_nonneg_left (by
      rw [show -γ * β = -β * γ by ring]
      linarith) hC)
  · have hyγ : 1 ≤ y^γ := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one h hγ
    rw [min_eq_left hyγ, inv_one, one_mul] at hInv
    have hpow : (1+y)^m ≤ (2*y)^m := Real.rpow_le_rpow (by linarith) (by linarith) hm
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hy.le] at hpow
    have hI : v⁻¹ ≤ (cv⁻¹ * (2:ℝ)^m) * y^m :=
      hInv.trans ((mul_le_mul_of_nonneg_right hpow (inv_pos.mpr hcv).le).trans_eq (by ring))
    have he := Real.rpow_le_rpow (inv_nonneg.mpr hv₀.le) hI hβ.le
    rw [Real.mul_rpow (by positivity : 0 ≤ cv⁻¹ * (2:ℝ)^m)
      (Real.rpow_nonneg hy.le m), ← Real.rpow_mul hy.le, mul_comm m β] at he
    exact he.trans (mul_le_mul_of_nonneg_left (by linarith [Real.rpow_nonneg hy.le (-β*γ)]) hC)

/-- The generator estimate for the negative power in the positive-profile
Lyapunov function, under the lower drift and upper volatility envelopes. -/
theorem positive_factor_inverse_lyapunov_bound
    {y b s smax A B p : ℝ} (hy : 0 < y) (hp : 0 < p)
    (hb : A - B*y ≤ b) (hs : 0 ≤ s) (hS : s ≤ smax)
    (hGap : (p+1)*smax^2/2 ≤ A) :
    (-p) * y^(-p-1) * b + p*(p+1) * y^(-p-2) * (s * Real.sqrt y)^2 / 2 ≤
      p*B*y^(-p) := by
  have hsq := pow_le_pow_left₀ hs hS 2
  have hpm : 0 ≤ p + 1 := by positivity
  have hh : (p+1)*s^2/2 ≤ (p+1)*smax^2/2 := by gcongr
  have hyy : y^(-p-2) * y = y^(-p-1) := by
    nth_rw 2 [← Real.rpow_one y]
    rw [← Real.rpow_add hy]
    congr 1
    ring
  have hyy' : y^(-p-1) * y = y^(-p) := by
    nth_rw 2 [← Real.rpow_one y]
    rw [← Real.rpow_add hy]
    congr 1
    ring
  rw [mul_pow,Real.sq_sqrt hy.le]
  have h₁ := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ p * y^(-p-1) from mul_nonneg hp.le (Real.rpow_nonneg hy.le _))
  have h₂ := mul_le_mul_of_nonneg_left (hh.trans hGap)
    (show 0 ≤ p * y^(-p-1) from mul_nonneg hp.le (Real.rpow_nonneg hy.le _))
  have he : p*(p+1) * y^(-p-2) * (s^2*y) / 2 =
      (p*y^(-p-1))*((p+1)*s^2/2) := by
    rw [← hyy]
    ring
  rw [he, ← hyy']
  nlinarith only [h₁,h₂]

end LSV
