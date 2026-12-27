/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Radial

/-!
# Sublinear power of the quotient M/L in (5.2)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Slice
variable (S : Slice) {α b : ℝ}

def ratio := |∫ y, S.u y * y ∂ray| / S.L

theorem ratio_nonneg : 0 ≤ S.ratio := div_nonneg (abs_nonneg _) S.L_pos.le

theorem ratio_power (hw : S.mode = .weighted) (hα : 0 < α) (hb : 1 < b)
    (hi : Integrable (S.budget α b) ray) {j : ℝ} (hj : 0 < j) :
    S.ratio^j ≤ ((2:ℝ)^b * 2)^(j/b) * S.total α b^(j*(1+1/α)/b) := by
  let B := S.total α b
  have hp : 0 < B := one_pos.trans_le (S.total_ge hi)
  have hl := S.L_pos
  have hb' : 0 < b := one_pos.trans hb
  have he : S.L⁻¹ ≤ 2*B^(1/α) := by
    have hu := rpow_le_rpow (by positivity) (S.inverse_cost hw hα hi) (by positivity : 0 ≤ 1/α)
    rw [mul_rpow (by positivity) hp.le,← rpow_mul (by positivity),← rpow_mul (by positivity),
      mul_one_div_cancel hα.ne',rpow_one,rpow_one] at hu
    exact hu
  have h₁ : S.ratio^b ≤ ((2:ℝ)^b * 2)*B^(1+1/α) := by
    have h := mul_le_mul (S.first_cost hw hb hi) he (by positivity) (by positivity)
    rw [ratio,div_rpow (abs_nonneg _) hl.le,rpow_add hp,rpow_one]
    rw [rpow_sub_one hl.ne' b] at h
    convert h using 1
    · field_simp
    unfold B
    ring
  have h₂ := rpow_le_rpow (rpow_nonneg S.ratio_nonneg b) h₁ (by positivity : 0 ≤ j/b)
  rw [← rpow_mul S.ratio_nonneg,mul_div_cancel₀ _ hb'.ne',
    mul_rpow (by positivity) (by positivity),← rpow_mul hp.le,
    show (1+1/α)*(j/b) = j*(1+1/α)/b by ring] at h₂
  exact h₂

end Slice

theorem sublinear {γ K ε : ℝ} (hγ : 0 < γ) (h : γ < 1) (hK : 0 < K) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ≥ (1:ℝ), K*x^γ ≤ ε*(x-1)+C := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr h)).const_mul K
  rw [mul_zero] at ht
  obtain ⟨R,hR⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨K*|R|^γ + ε,by positivity,fun x hx => ?_⟩
  have hp := one_pos.trans_le hx
  rcases le_total x R with h₀|h₀
  · have hh := rpow_le_rpow hp.le (h₀.trans (le_abs_self R)) hγ.le
    linarith only [mul_le_mul_of_nonneg_left hh hK.le,mul_nonneg hε.le (sub_nonneg.mpr hx),hε]
  have hh : K * x^(-(1-γ)) < ε := hR _ h₀
  rw [show -(1-γ) = γ-1 by ring,rpow_sub_one hp.ne',← mul_div_assoc,div_lt_iff₀ hp] at hh
  linarith only [hh,show 0 ≤ K*|R|^γ by positivity]

end
end LSV.Calibration.CIR
