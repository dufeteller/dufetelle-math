import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! Fourier market rank and coupon bounds for two trigonometric curves. -/

open scoped ComplexConjugate NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The symmetric real-linear two-quote tangent has the gap between the
factor mean and the norm of the doubled harmonic as its lower budget. -/
theorem norm_twoCurveFourier_tangent_ge {m : ℝ} (hm : 0 ≤ m) (ζ c : ℂ) :
    (m-‖ζ‖)*‖c‖ ≤ ‖(m:ℂ)*c+ζ*conj c‖ := by
  have h := (norm_sub_le ((m:ℂ)*c+ζ*conj c) (ζ*conj c))
  rw [add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hm] at h
  rw [norm_mul,Complex.norm_conj] at h
  rw [sub_mul]
  linarith only [h]

/-- The doubled harmonic determines the explicit inverse of the
linearized two-curve market, preserving exact complex signs. -/
theorem existsUnique_twoCurveFourier_tangent_inverse {m : ℝ}
    (ζ b : ℂ) (hm : ‖ζ‖ < m) :
    ∃! c : ℂ, (m:ℂ)*c+ζ*conj c = b := by
  have hm₀ := (norm_nonneg ζ).trans_lt hm
  let δ := m^2-‖ζ‖^2
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact sub_pos.mpr (pow_lt_pow_left₀ hm (norm_nonneg _) (by norm_num))
  have hδc : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hNorm : ζ*conj ζ = ((‖ζ‖^2:ℝ):ℂ) := by
    rw [Complex.mul_conj,Complex.sq_norm]
  let c := ((m:ℂ)*b-ζ*conj b)/(δ:ℂ)
  have he : (m:ℂ)*c+ζ*conj c = b := by
    dsimp only [c]
    rw [map_div₀,map_sub,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,
      Complex.conj_conj]
    field_simp [hδc]
    change (m:ℂ)*((m:ℂ)*b-ζ*conj b)+ζ*((m:ℂ)*conj b-b*conj ζ) = b*(δ:ℂ)
    rw [show (δ:ℂ) = (m:ℂ)^2-ζ*conj ζ by
      dsimp only [δ]
      push_cast
      rw [hNorm,Complex.ofReal_pow] ]
    ring
  refine ⟨c,he,?_⟩
  intro d hd
  have h := norm_twoCurveFourier_tangent_ge hm₀.le ζ (d-c)
  have hz : (m:ℂ)*(d-c)+ζ*conj (d-c) = 0 := by
    rw [map_sub,mul_sub,mul_sub]
    calc
      _ = ((m:ℂ)*d+ζ*conj d)-((m:ℂ)*c+ζ*conj c) := by ring
      _ = 0 := by rw [hd,he,sub_self]
  rw [hz,norm_zero] at h
  have hN := nonpos_of_mul_nonpos_right h (sub_pos.mpr hm)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hN (norm_nonneg _)))

/-- The nominal-one reset coupon uses only the constant, first and
second frequencies in the observed log return. -/
noncomputable def twoCurveResetCoupon (k r : ℝ) : ℝ :=
  (1-Real.cos (k*r))^2/4

theorem twoCurveResetCoupon_harmonics (k r : ℝ) :
    twoCurveResetCoupon k r = 3/8-Real.cos (k*r)/2+Real.cos (2*k*r)/8 := by
  rw [twoCurveResetCoupon,show 2*k*r = 2*(k*r) by ring,Real.cos_two_mul]
  ring

/-- The coupon Lipschitz constant multiplies the spot-response and the
calibration residual budgets without further factors. -/
theorem twoCurveResetCoupon_lipschitz (k : ℝ) :
    LipschitzWith (Real.nnabs k) (twoCurveResetCoupon k) := by
  apply lipschitzOnWith_univ.mp
  apply convex_univ.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun r => (1-Real.cos (k*r))*Real.sin (k*r)*k/2)
  · intro r _
    apply HasDerivAt.hasDerivWithinAt
    have hLin := (hasDerivAt_id r).const_mul k
    have hcos : HasDerivAt (fun z => Real.cos (k*z)) (-Real.sin (k*r)*k) r := by
      simpa only [id_eq,mul_one] using hLin.cos
    convert ((HasDerivAt.const_sub 1 hcos).pow 2).div_const 4 using 1
    · funext z
      rfl
    · ring
  · intro r _
    exact_mod_cast (show ‖(1-Real.cos (k*r))*Real.sin (k*r)*k/2‖ ≤ |k| by
      have h₁ : 0 ≤ 1-Real.cos (k*r) := sub_nonneg.mpr (Real.cos_le_one _)
      have h₂ : 1-Real.cos (k*r) ≤ 2 := by linarith only [Real.neg_one_le_cos (k*r)]
      rw [Real.norm_eq_abs,abs_div,abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
      have h := mul_le_mul h₂ (Real.abs_sin_le_one (k*r)) (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      nlinarith only [mul_le_mul_of_nonneg_right h (abs_nonneg k)])

end DufetelleMath.MathematicalFinance
