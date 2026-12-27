/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Pointwise bounds for the regularized coefficients in logarithmic factor coordinates. -/
set_option autoImplicit false
namespace LSV.HestonPreparation
noncomputable section

def regularizedEta (ξ ε y : ℝ) : ℝ := ξ / Real.sqrt (y+ε)

def regularizedDrift (κ θ ξ ε y : ℝ) : ℝ :=
  κ*θ/y - κ - ξ^2/(2*(y+ε))

theorem regularized_eta_positive (ξ ε y : ℝ) (hξ : 0<ξ) (he : 0<ε)
    (hy : 0<y) : 0<regularizedEta ξ ε y := by
  unfold regularizedEta
  exact div_pos hξ (Real.sqrt_pos.mpr (add_pos hy he))

theorem regularized_eta_upper (ξ ε y : ℝ) (hξ : 0<ξ) (he : 0<ε)
    (hy : 0<y) : regularizedEta ξ ε y ≤ ξ/Real.sqrt ε := by
  unfold regularizedEta
  exact div_le_div_of_nonneg_left hξ.le (Real.sqrt_pos.mpr he)
    (Real.sqrt_le_sqrt (by linarith))

theorem regularized_eta_square (ξ ε y : ℝ) (he : 0<ε) (hy : 0<y) :
    (regularizedEta ξ ε y)^2 = ξ^2/(y+ε) := by
  rw [regularizedEta, div_pow, Real.sq_sqrt (add_pos hy he).le]

theorem regularized_inverse_eta_square (ξ ε y : ℝ) (hξ : 0<ξ)
    (he : 0<ε) (hy : 0<y) : (regularizedEta ξ ε y)⁻¹ ^ (2:ℕ) = (y+ε)/ξ^2 := by
  rw [inv_pow, regularized_eta_square ξ ε y he hy]
  field_simp [hξ.ne', (add_pos hy he).ne'] <;> ring

theorem regularized_drift_lower (κ θ ξ ε y : ℝ) (hν : ξ^2/2 ≤ κ*θ)
    (hy : 0<y) (he : 0<ε) : -κ ≤ regularizedDrift κ θ ξ ε y := by
  have h₁ : (ξ^2/2)/(y+ε) ≤ (ξ^2/2)/y :=
    div_le_div_of_nonneg_left (by positivity) hy (by linarith)
  have h₂ : (ξ^2/2)/y ≤ κ*θ/y := div_le_div_of_nonneg_right hν hy.le
  have heq : ξ^2/(2*(y+ε)) = (ξ^2/2)/(y+ε) := by
    field_simp [(add_pos hy he).ne']
    <;> ring
  unfold regularizedDrift
  rw [heq]
  linarith

theorem regularized_drift_upper (κ θ ξ ε y : ℝ) (hκ : 0≤κ)
    (hy : 0<y) (he : 0<ε) : regularizedDrift κ θ ξ ε y ≤ κ*θ/y := by
  unfold regularizedDrift
  have h : 0≤ξ^2/(2*(y+ε)) := by positivity
  linarith

-- A1: the one-sided growth uses a constant independent of epsilon.
theorem log_drift_one_sided (κ θ ξ ε z : ℝ) (hκ : 0<κ) (hθ : 0<θ)
    (hν : ξ^2/2 ≤ κ*θ) (he : 0<ε) :
    z*regularizedDrift κ θ ξ ε (Real.exp z) ≤ max κ (κ*θ)*(1+z^2) := by
  have hC : 0≤max κ (κ*θ) := hκ.le.trans (le_max_left _ _)
  have hpos : 0<Real.exp z := Real.exp_pos _
  have habs : |z|≤1+z^2 := by
    have h := sq_nonneg (|z|-1/2)
    nlinarith only [sq_abs z, h]
  by_cases hz : 0≤z
  · have hy : 1≤Real.exp z := Real.one_le_exp_iff.mpr hz
    have hb := regularized_drift_upper κ θ ξ ε (Real.exp z) hκ.le hpos he
    have hdiv : κ*θ/Real.exp z ≤ κ*θ := by
      apply (div_le_iff₀ hpos).2
      nlinarith only [mul_nonneg (mul_nonneg hκ.le hθ.le) (sub_nonneg.mpr hy)]
    calc
      _ ≤ z*(κ*θ) := mul_le_mul_of_nonneg_left (hb.trans hdiv) hz
      _ = κ*θ*|z| := by rw [abs_of_nonneg hz]; ring
      _ ≤ max κ (κ*θ)*|z| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left habs hC
  · have hz' : z≤0 := le_of_not_ge hz
    have hb := regularized_drift_lower κ θ ξ ε (Real.exp z) hν hpos he
    calc
      _ ≤ z*(-κ) := mul_le_mul_of_nonpos_left hb hz'
      _ = κ*|z| := by rw [abs_of_nonpos hz']; ring
      _ ≤ max κ (κ*θ)*|z| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left habs hC

-- A2: exact projection/clamp algebra before the pushforward measure.
def clampLog (R z : ℝ) : ℝ := max (-R) (min R z)

theorem clampLog_bounds (R z : ℝ) (hR : 0≤R) : -R≤clampLog R z ∧ clampLog R z≤R := by
  unfold clampLog
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clampLog_eq_of_bounds (R z : ℝ) (hl : -R≤z) (hu : z≤R) : clampLog R z=z := by
  simp [clampLog, min_eq_right hu, max_eq_right hl]

theorem clampLog_exp_upper (R z p : ℝ) (hR : 0≤R) (hp : 0≤p) :
    Real.exp (p*clampLog R z) ≤ 1+Real.exp (p*z) := by
  by_cases h : z < -R
  · have hm : clampLog R z = -R := by
      unfold clampLog
      exact max_eq_left ((min_le_right R z).trans h.le)
    rw [hm]
    have he : Real.exp (p*(-R))≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hp (by linarith))
    linarith [Real.exp_pos (p*z)]
  · have hm : clampLog R z ≤ z := max_le (le_of_not_gt h) (min_le_right _ _)
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm hp)
    linarith

theorem clampLog_exp_inverse_upper (R z p : ℝ) (hR : 0≤R) (hp : 0≤p) :
    Real.exp (-p*clampLog R z) ≤ 1+Real.exp (-p*z) := by
  by_cases h : R < z
  · have hm : clampLog R z=R := by
      rw [clampLog,min_eq_left h.le,max_eq_right (by linarith)]
    rw [hm]
    have he : Real.exp (-p*R)≤1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hR)
    linarith [Real.exp_pos (-p*z)]
  · have hm : z≤clampLog R z := by
      unfold clampLog
      rw [min_eq_right (le_of_not_gt h)]
      exact le_max_right _ _
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (by linarith : -p≤0))
    linarith

end
end LSV.HestonPreparation
