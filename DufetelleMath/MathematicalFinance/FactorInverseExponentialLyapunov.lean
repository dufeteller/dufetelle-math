import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! The inverse-factor Feynman--Kac test used for the mixed curve
and strike market. -/

open Real
open scoped Topology

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The test for the inverse-factor occupation potential. -/
noncomputable def inverseFactorLyapunov (r y : ℝ) : ℝ := 1+y^(-r)

/-- The two spatial derivatives are explicit on the positive
factor domain. -/
theorem inverseFactorLyapunov_variations {r y : ℝ} (hy : 0 < y) :
    HasDerivAt (inverseFactorLyapunov r) ((-r)*y^(-r-1)) y ∧
    HasDerivAt (fun z => (-r)*z^(-r-1)) (r*(r+1)*y^(-r-2)) y := by
  have h₁ := (Real.hasDerivAt_rpow_const (p := -r) (Or.inl hy.ne'))
  have h₂ := (Real.hasDerivAt_rpow_const (p := -r-1) (Or.inl hy.ne'))
  refine ⟨HasDerivAt.const_add 1 h₁,?_⟩
  convert h₂.const_mul (-r) using 1
  rw [show -r-1-1 = -r-2 by ring]
  ring

/-- A strict drift margin above the repulsive inverse-power
generator term yields an explicit bound for the generator plus
the inverse-factor occupation potential. -/
theorem inverseFactorLyapunov_generator_potential_le
    {r η A B ξ y drift halfVar : ℝ}
    (hr : 0 < r) (hη : 0 < η) (hB : 0 ≤ B) (hy : 0 < y)
    (hDrift : A-B*y ≤ drift) (hVar : halfVar ≤ ξ^2*y/2)
    (hMargin : η < r*(A-(r+1)*ξ^2/2)) :
    let c := r*(A-(r+1)*ξ^2/2)-η
    let a := (c/η)^(1/r)
    let C := r*B+η/a
    drift*deriv (inverseFactorLyapunov r) y+
      halfVar*deriv (deriv (inverseFactorLyapunov r)) y+
      η/y*inverseFactorLyapunov r y ≤ C*inverseFactorLyapunov r y := by
  dsimp only
  let c := r*(A-(r+1)*ξ^2/2)-η
  let a := (c/η)^(1/r)
  have hc : 0 < c := sub_pos.mpr hMargin
  have ha : 0 < a := Real.rpow_pos_of_pos (div_pos hc hη) _
  obtain ⟨h₁,h₂⟩ := inverseFactorLyapunov_variations (r := r) hy
  have hDeriv : ∀ᶠ z in 𝓝 y, deriv (inverseFactorLyapunov r) z = (-r)*z^(-r-1) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
    exact (inverseFactorLyapunov_variations (r := r) hz).1.deriv
  rw [h₁.deriv,Filter.EventuallyEq.deriv_eq hDeriv,h₂.deriv]
  have hD₁ : (-r)*y^(-r-1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (Real.rpow_nonneg hy.le _)
  have hD₂ : 0 ≤ r*(r+1)*y^(-r-2) := by positivity
  have hY₁ : y^(-r-1)*y = y^(-r) := by
    rw [← Real.rpow_add_one hy.ne',show -r-1+1 = -r by ring]
  have hY₂ : y^(-r-2)*y = y^(-r-1) := by
    rw [← Real.rpow_add_one hy.ne',show -r-2+1 = -r-1 by ring]
  have hPot : η/y*inverseFactorLyapunov r y = η/y+η*y^(-r-1) := by
    rw [inverseFactorLyapunov]
    field_simp [hy.ne']
    rw [mul_comm y (y^(-r-1)),hY₁]
  have hTerm : η/y-c*y^(-r-1) ≤ η/a := by
    by_cases h : y ≤ a
    · have hA : a^r = c/η := by
        dsimp only [a]
        rw [← Real.rpow_mul (div_nonneg hc.le hη.le),one_div_mul_cancel hr.ne',Real.rpow_one]
      have hPow : y^r ≤ c/η := by rw [← hA]; exact Real.rpow_le_rpow hy.le h hr.le
      have he : η ≤ c*y^(-r) := by
        rw [Real.rpow_neg hy.le]
        exact (le_div_iff₀ (Real.rpow_pos_of_pos hy r)).2 ((le_div_iff₀ hη).1 hPow |>.trans_eq' (by ring))
      have he' : η/y ≤ c*y^(-r-1) := by
        apply (div_le_iff₀ hy).2
        rw [mul_assoc,hY₁]
        exact he
      linarith only [he', div_nonneg hη.le ha.le]
    · have ht : 0 ≤ c*y^(-r-1) := by positivity
      have hRat := div_le_div_of_nonneg_left hη.le ha (le_of_lt (lt_of_not_ge h))
      linarith only [ht,hRat]
  calc
    _ ≤ (A-B*y)*((-r)*y^(-r-1))+(ξ^2*y/2)*(r*(r+1)*y^(-r-2))+
          η/y*inverseFactorLyapunov r y :=
      add_le_add (add_le_add (mul_le_mul_of_nonpos_right hDrift hD₁)
        (mul_le_mul_of_nonneg_right hVar hD₂)) le_rfl
    _ = r*B*y^(-r)+(η/y-c*y^(-r-1)) := by
      rw [hPot]
      dsimp only [c]
      linear_combination -(-B*r)*hY₁+(ξ^2/2*r*(r+1))*hY₂
    _ ≤ r*B*y^(-r)+η/a := add_le_add le_rfl hTerm
    _ ≤ _ := by
      unfold inverseFactorLyapunov
      nlinarith only [mul_nonneg hr.le hB, mul_nonneg (div_nonneg hη.le ha.le) (Real.rpow_nonneg hy.le (-r))]

end DufetelleMath.MathematicalFinance
