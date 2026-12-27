/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FactorTransfer

/-!
# Three finite exponents for the direct criterion at a Lipschitz target
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace Direct
variable {ν b p r s x y z A : ℝ}

theorem exponents (hν : 1 < ν) (hb : 1 < b) (he : 1/b+1/ν < 1) :
    ∃ (p : ℝ) (m : ℕ), 1 < p ∧ p < ν ∧ 2 ≤ m ∧ ν ≤ m ∧ 1/b+1/p+1/(m:ℝ) ≤ 1 := by
  have hn := zero_lt_one.trans hν
  have ht := zero_lt_one.trans hb
  obtain ⟨q,hq,hq'⟩ := exists_between (show 1/ν < 1-1/b by linarith)
  have hq₀ := (one_div_pos.mpr hn).trans hq
  have hp := one_div_pos.mpr hq₀
  have ha : 1/(1/q) = q := by field_simp
  have hc : 0 < 1-1/b-1/(1/q) := by linarith
  obtain ⟨m,hm⟩ := exists_nat_ge (max 2 (max ν (1/(1-1/b-1/(1/q)))))
  obtain ⟨hm₂,hh⟩ := max_le_iff.mp hm
  obtain ⟨hm₁,hm₃⟩ := max_le_iff.mp hh
  have hm₀ : 0 < (m:ℝ) := hn.trans_le hm₁
  refine ⟨1/q,m,(lt_div_iff₀ hq₀).mpr (by linarith [one_div_pos.mpr ht]),?_,
    by exact_mod_cast hm₂,hm₁,?_⟩
  · rw [div_lt_iff₀ hq₀]
    linarith [(div_lt_iff₀ hn).mp hq]
  linarith [(div_le_iff₀ hm₀).mpr (show 1 ≤ (1-1/b-1/(1/q))*m by
    linarith [(div_le_iff₀ hc).mp hm₃])]

theorem root (ha : 1 ≤ A) (hx : 0 ≤ x) (hb : 0 < b) (hu : x^b ≤ A) :
    1+x ≤ 2*A^(1/b) := by
  have hh := rpow_le_rpow (rpow_nonneg hx _) hu (one_div_pos.mpr hb).le
  rw [← rpow_mul hx,mul_one_div_cancel hb.ne',rpow_one] at hh
  linarith [one_le_rpow ha (one_div_pos.mpr hb).le]

theorem three (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hb : 0 < b) (hp : 0 < p) (hr : 0 < r) (he : 1/b+1/p+1/r ≤ 1)
    (ha : 1 ≤ A) (hu : x^b ≤ A) (hv : y^p ≤ A) (hw : z^r ≤ A) :
    (1+z)*((1+x)*(1+y)) ≤ 8*A := by
  have ha' := zero_lt_one.trans_le ha
  have hh := mul_le_mul (root ha hz hr hw)
    (mul_le_mul (root ha hx hb hu) (root ha hy hp hv) (by positivity) (by positivity))
      (by positivity) (by positivity)
  refine hh.trans ?_
  have hl := rpow_le_rpow_of_exponent_le ha he
  rw [rpow_one,rpow_add ha',rpow_add ha'] at hl
  linarith only [hl]

end Direct

end
end LSV.Calibration.CIR
