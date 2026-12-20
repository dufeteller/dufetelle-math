import DufetelleMath.MathematicalFinance.HestonTwoCellLobattoTail

/-! Exact interpolation inequalities for the two published price grids. -/

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- The order-zero rectangular tail has a closed geometric budget. -/
theorem hestonLobatto_value_tail_le (p : ℕ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    128*(∑' k : ℕ × ℕ, if p < k.1 ∨ p < k.2 then q^(k.1+k.2) else 0) ≤
      256*q^(p+1)/(1-q)^2 := by
  have hr : chebyshevDerivativeTailRatio p 0 q = q := by simp [chebyshevDerivativeTailRatio]
  have hRatio := hr.trans_lt hq₁
  have h := tsum_chebyshevLobatto_tensor_majorant_le p 0 0 hq₀ hq₁ hRatio hRatio
  simp only [chebyshevDerivativeMajorant,Nat.mul_zero,pow_zero,one_mul,hr,
    tsum_geometric_of_lt_one hq₀ hq₁] at h
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 128)).trans_eq ?_
  field_simp [sub_ne_zero.mpr hq₁.ne']
  <;> ring

/-- The primary and fallback grids both fit inside the published complex disk
and have geometric derivative tails through order two. -/
theorem hestonLobatto_campaign_radius_and_ratios (r : ℕ) (hr : r ≤ 2) :
    (1/25 : ℝ)*((7+7⁻¹)/2) < 4/25 ∧ (3/40 : ℝ)*((7/2+(7/2)⁻¹)/2) < 4/25 ∧
      chebyshevDerivativeTailRatio 14 r (1/7) < 1 ∧ chebyshevDerivativeTailRatio 25 r (2/7) < 1 := by
  interval_cases r <;> norm_num [chebyshevDerivativeTailRatio]

/-- With the published geometric parameters, the pure interpolation tails
for price are below the indicated exact decimal bounds. -/
theorem hestonLobatto_campaign_value_tail_bounds :
    128*(∑' k : ℕ × ℕ, if 14 < k.1 ∨ 14 < k.2 then (1/7:ℝ)^(k.1+k.2) else 0) < 8/10^11 ∧
    128*(∑' k : ℕ × ℕ, if 25 < k.1 ∨ 25 < k.2 then (2/7:ℝ)^(k.1+k.2) else 0) < 4/10^12 := by
  constructor
  · exact (hestonLobatto_value_tail_le 14 (by norm_num : (0 : ℝ) ≤ 1/7) (by norm_num)).trans_lt (by norm_num)
  · exact (hestonLobatto_value_tail_le 25 (by norm_num : (0 : ℝ) ≤ 2/7) (by norm_num)).trans_lt (by norm_num)

end DufetelleMath.MathematicalFinance
