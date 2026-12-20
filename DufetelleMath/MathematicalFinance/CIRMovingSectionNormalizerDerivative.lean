import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Differentiating the exact constant-section normalizer under gamma tilt. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

/-- The factor-constant section's gamma normalizer has a logarithmic
slope of `-ν/(2*rate+α)` in the inverse tilt parameter. -/
theorem hasDerivAt_cirMovingSectionNormalizer {ν rate α : ℝ} (hr : 0 < rate) (hα : 0 ≤ α) :
    HasDerivAt (fun a : ℝ => (rate/(rate+a/2))^ν)
      ((-ν/(2*rate+α))*(rate/(rate+α/2))^ν) α := by
  have hd : 0 < rate+α/2 := add_pos_of_pos_of_nonneg hr (by positivity)
  have he : 0 < rate/(rate+α/2) := div_pos hr hd
  have hden : HasDerivAt (fun a : ℝ => rate+a/2) (1/2 : ℝ) α :=
    ((hasDerivAt_id α).div_const 2).const_add rate
  have H := (hasDerivAt_const α rate).div hden hd.ne'
  have Hpow := H.rpow_const (p := ν) (Or.inl he.ne')
  refine Hpow.congr_deriv ?_
  change (0*(rate+α/2)-rate*(1/2))/(rate+α/2)^2*ν*(rate/(rate+α/2))^(ν-1) = _
  rw [Real.rpow_sub_one he.ne']
  field_simp [hr.ne',hd.ne',show 2*rate+α ≠ 0 by positivity]
  ring

/-- The normalizer follows the same exact slope along a differentiable time path. -/
theorem hasDerivAt_cirMovingSectionNormalizer_time {ν rate t a' : ℝ} {a : ℝ → ℝ}
    (hr : 0 < rate) (ha : 0 ≤ a t) (hD : HasDerivAt a a' t) :
    HasDerivAt (fun s : ℝ => (rate/(rate+a s/2))^ν)
      ((-ν*a'/(2*rate+a t))*(rate/(rate+a t/2))^ν) t := by
  have h := (hasDerivAt_cirMovingSectionNormalizer (ν := ν) hr ha).comp t hD
  exact h.congr_deriv (by ring)

end DufetelleMath.MathematicalFinance
