/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.Hypotheses
import LSV.Interval.DissipationForm
import LSV.Interval.Gradient

/-!
# Entropy dissipation with a variable correlation gap

The local gap is retained in the quadratic form, in both Young estimates,
and when recovering the unweighted spatial scores.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Calibration.V5
noncomputable section

/-- Absorb the scalar score in (46) at exactly the dual order in (9). -/
theorem scalar_error {h ω w : ℝ} (hh : 1 < h) (ho : 0 < ω) (hw : 0 < w) (t S : ℝ) :
    t^2 * (1 + S^2) / (ω*w) ≤ (ω*w)^(-h) / h +
      (t^2 * (1+S^2))^(conjExponent h) / conjExponent h := by
  have he := Real.young_inequality_of_nonneg (inv_pos.mpr (mul_pos ho hw)).le
    (by positivity : 0 ≤ t^2 * (1+S^2)) (Real.HolderConjugate.conjExponent hh)
  rwa [inv_rpow (mul_pos ho hw).le, ← Real.rpow_neg (mul_pos ho hw).le, mul_comm,
    ← div_eq_mul_inv] at he

/-- Entropy absorption in section 6.2, before integration. -/
theorem entropy_absorption {ω η : ℝ} (ho : 0 < ω) (hη : 0 < η) (t g : ℝ) :
    2*t*|g| ≤ t^2/8 * ω * (η*g)^2 + 8*(ω*η^2)⁻¹ := by
  have hp := mul_pos ho (sq_pos_of_pos hη)
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,mul_assoc (8:ℝ),inv_mul_cancel₀ hp.ne']
  have he := sq_nonneg (t*ω*η^2*|g| - 8)
  rw [sub_sq, mul_pow _ |g|,sq_abs] at he
  linarith only [he]

/-- Equations (45)–(46). The scalar numerator J is separated from
the coefficient costs, so the estimate can be used at Lipschitz regularity. -/
theorem weighted_dissipation {ρ a w : ℝ} (hρ : |ρ| < 1) (ha : 0 < a) (hw : 0 < w)
    (u v J l k b : ℝ) :
    -(1/2:ℝ)*(u^2 + 2*ρ*u*v + v^2) +
      u*(J/(2*sqrt (a*w)) - sqrt (a*w)*l/2 - k) + v*b +
      (1-|ρ|)/4 * (u^2 + v^2) ≤
    3 * (J^2 / (4*a)) / ((1-|ρ|)*w) +
      (3*(a*w*l^2/4 + k^2) + b^2) / (1-|ρ|) := by
  have ho := sub_pos.mpr hρ
  refine (LSV.Interval.dissipative_form le_rfl hρ u v _ _ k b).trans_eq ?_
  rw [div_pow,div_pow,mul_pow, mul_pow, sq_sqrt (mul_pos ha hw).le]
  field_simp
  ring

/-- Additive form of (50). The two negative powers have the same order. -/
theorem unweighted_scores {r ω a w η : ℝ} (hr : 1 < r) (hr' : r < 2)
    (ho : 0 < ω) (ha : 0 < a) (hw : 0 < w) (hη : 0 < η) (H g : ℝ) :
    |H|^r + |g|^r ≤ (a⁻¹ + 1) * ω * ((sqrt (a*w)*H)^2 + (η*g)^2) +
      ((ω*w)^(-(r/(2-r))) + (ω*η^2)^(-(r/(2-r)))) := by
  have h₁ := LSV.Interval.remove_weight hr hr' (mul_pos ho hw) H
  have h₂ := LSV.Interval.remove_weight hr hr' (mul_pos ho (sq_pos_of_pos hη)) g
  rw [mul_pow (sqrt _),sq_sqrt (mul_pos ha hw).le]
  have h₃ : a⁻¹ * ω * (a*w*H^2) = ω*w*H^2 := by field_simp
  linarith only [h₁,h₂,h₃,show 0 ≤ ω*(a*w*H^2) by positivity,
    show 0 ≤ a⁻¹*ω*(η*g)^2 by positivity]

variable {d : Data} {P : Potential d} {D : Directions d}

/-- Equation (33). Four factors of the envelope can all be absorbed
using one rate. No Gaussian lower bound on U occurs. -/
theorem Potential.dominated_fourth (P : Potential d) {rate' : ℝ}
    (hl : P.rate + 4*P.alpha ≤ rate') :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 d.T, ∀ y ∈ d.I, ∀ j : ℕ, j ≤ 4 →
      (1 + P.R (t,y) + P.U (t,y) + |P.Ut (t,y)| + |P.Uy (t,y)| + |P.Uyy (t,y)|)^j *
        exp (-rate' * P.U (t,y)) ≤ C * P.G y := by
  obtain ⟨A,hA,h⟩ := P.envelope
  refine ⟨A^4,by positivity,fun t ht y hy j hj => ?_⟩
  let b := 1 + P.R (t,y) + P.U (t,y) + |P.Ut (t,y)| + |P.Uy (t,y)| + |P.Uyy (t,y)|
  have hu := P.lower t ht y hy
  have hb : 1 ≤ b := by
    unfold b
    linarith [P.upper t ht y hy, abs_nonneg (P.Ut (t,y)), abs_nonneg (P.Uy (t,y)),
      abs_nonneg (P.Uyy (t,y))]
  have he := (pow_le_pow_right₀ hb hj).trans
    (pow_le_pow_left₀ (zero_le_one.trans hb) (h t ht y hy) 4)
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [mul_pow,← exp_nat_mul, mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (exp_le_exp.mpr ?_).trans (P.majorant t ht y hy)
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hl (zero_le_one.trans hu)]

end
end LSV.Calibration.V5
