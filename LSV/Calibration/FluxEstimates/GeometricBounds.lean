/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.RootWeightedIntegralEstimate

open MeasureTheory Set Filter
namespace LSV.FluxEstimates
noncomputable section

theorem min_le_geometric (a b θ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ : 0 < θ) (hθ1 : θ < 1) : min a b ≤ a^(1-θ)*b^θ := by
  have hc : 0 < 1-θ := by linarith
  by_cases hab : a ≤ b
  · rw [min_eq_left hab]
    calc
      a = a^(1-θ)*a^θ := by
        by_cases haz : a = 0
        · simp [haz, Real.zero_rpow hc.ne', Real.zero_rpow hθ.ne']
        · rw [← Real.rpow_add (lt_of_le_of_ne ha (Ne.symm haz)), sub_add_cancel, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hθ.le) (Real.rpow_nonneg ha _)
  · have hba := le_of_not_ge hab
    rw [min_eq_right hba]
    calc
      b = b^(1-θ)*b^θ := by
        by_cases hbz : b = 0
        · simp [hbz, Real.zero_rpow hc.ne', Real.zero_rpow hθ.ne']
        · rw [← Real.rpow_add (lt_of_le_of_ne hb (Ne.symm hbz)), sub_add_cancel, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hb hba hc.le) (Real.rpow_nonneg hb _)

theorem fractional_defect_bound (u s : ℝ) (hu : 0 ≤ u) (hs : 0 < s) (hs1 : s ≤ 1) :
    u/(1+u) ≤ u^s := by
  by_cases huz : u = 0
  · simp [huz, Real.zero_rpow hs.ne']
  have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm huz)
  have hden : 0 < 1+u := by positivity
  by_cases hu1 : u ≤ 1
  · have h : u/(1+u) ≤ u := (div_le_iff₀ hden).2 (by nlinarith [sq_nonneg u])
    exact h.trans (by
      calc
        u = u^(1:ℝ) := (Real.rpow_one u).symm
        _ ≤ u^s := Real.rpow_le_rpow_of_exponent_ge hup hu1 hs1)
  · have h : u/(1+u) ≤ 1 := (div_le_iff₀ hden).2 (by linarith)
    exact h.trans (by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) (le_of_not_ge hu1) hs.le)

-- Interpolation factorization: identity only needs q,D >= 0 and M > 0.
theorem inverse_budget_factor (q D M β : ℝ) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hM : 0 < M) (hβ : 0 < β) :
    q^(1-β/(1+β))*(D/M)^(β/(1+β)) =
      (q*M^(-β))^(1-β/(1+β))*D^(β/(1+β)) := by
  have hd : 1+β ≠ 0 := by positivity
  have he : (-β)*(1-β/(1+β)) = -(β/(1+β)) := by field_simp [hd] <;> ring
  rw [Real.div_rpow hD hM.le, Real.mul_rpow hq (Real.rpow_nonneg hM.le _),
    ← Real.rpow_mul hM.le, he, Real.rpow_neg hM.le]
  ring

theorem min_inverse_budget (q D M β : ℝ) (hq : 0 ≤ q) (hD : 0 ≤ D)
    (hM : 0 < M) (hβ : 0 < β) :
    min q (D/M) ≤ (q*M^(-β))^(1-β/(1+β))*D^(β/(1+β)) := by
  rw [← inverse_budget_factor q D M β hq hD hM hβ]
  apply min_le_geometric q (D/M) _ hq (div_nonneg hD hM.le)
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0 < 1+β)).2; linarith

end
end LSV.FluxEstimates
