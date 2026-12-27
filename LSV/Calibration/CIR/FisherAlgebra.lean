/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TimeDerivative

/-!
# Algebra of the regularized Fisher information for Lemma 3
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}


/-- The two principal terms are V = b R and XX = d V modulo errors.
For the scalar equation b is one or a and d is 2/a. -/
structure Estimates (κ p X XX V R H : ℝ) : Prop where
  positive : 0 ≤ p
  cost : 0 ≤ H
  fourth : X^4 ≤ p^3*H
  velocity : ∃ b ≥ κ, (V-b*R)^2 ≤ p*H
  curvature : ∃ d ≥ κ, (XX-d*V)^2 ≤ p*H

variable {p X XX V R H : ℝ}

theorem Estimates.first (h : Estimates κ p X XX V R H) (he : 0 < ε) :
    (X^2/(p+ε))^2 ≤ p*H := by
  have hp := h.positive
  have hh := h.cost
  rw [div_pow,div_le_iff₀ (by positivity),← pow_mul]
  exact h.fourth.trans (by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (le_add_of_nonneg_right he.le) 2)
      (mul_nonneg hp hh)
    linarith only [this])

theorem Estimates.velocity_bound (h : Estimates κ p X XX V R H) (hk : 0 < κ) :
    κ^2*R^2 ≤ 2*V^2 + 2*p*H := by
  obtain ⟨b,hb,he⟩ := h.velocity
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le hb 2) (sq_nonneg R)).trans ?_
  nlinarith only [he,sq_nonneg (2*V-b*R)]

theorem Estimates.absorb (h : Estimates κ p X XX V R H) (hk : 0 < κ) (he : 0 < ε) :
    κ^3/4*R^2 - XX*V + X^2/(p+ε)*V/2 ≤ (κ/2+2/κ)*p*H := by
  obtain ⟨d,hd,hd'⟩ := h.curvature
  have h₁ := mul_le_mul_of_nonneg_right hd (sq_nonneg V)
  have h₂ := mul_le_mul_of_nonneg_left (h.velocity_bound hk) (by positivity : 0 ≤ κ^2)
  have h₃ := mul_le_mul_of_nonneg_left h₁ hk.le
  have h₄ := h.first he
  apply le_of_mul_le_mul_left _ hk
  rw [← mul_assoc,← mul_assoc,mul_add κ _ (2/κ),mul_div_cancel₀ _ hk.ne']
  nlinarith only [h₂,h₃,hd',h₄,sq_nonneg (κ*V+2*(XX-d*V)),
    sq_nonneg (κ*V-X^2/(p+ε)),mul_nonneg h.positive h.cost]

theorem Estimates.bound (h : Estimates κ p X XX V R H)
    (hk : 0 < κ) (he : 0 < ε) (t : ℝ) :
    κ^3/4 * (t^2*R^2/(p+ε)) +
      (t*(X^2/(p+ε)) + t^2*((-XX*V + X^2/(p+ε)*V/2)/(p+ε))) ≤
        p + (1 + (κ/2+2/κ))*t^2*H := by
  have hp := h.positive
  have hh := h.cost
  have hf : t*(X^2/(p+ε)) ≤ p + t^2*H := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (h.first he) (sq_nonneg t)).trans ?_
    nlinarith only [sq_nonneg (p-t^2*H),mul_nonneg (mul_nonneg hp hh) (sq_nonneg t)]
  have hu : (κ^3/4*R^2 - XX*V + X^2/(p+ε)*V/2)/(p+ε) ≤ (κ/2+2/κ)*H := by
    rw [div_le_iff₀ (by positivity)]
    exact (h.absorb hk he).trans (by
      nlinarith only [show 0 ≤ (κ/2+2/κ)*H*ε by positivity])
  simp only [div_eq_mul_inv] at hu hf ⊢
  linarith only [hf,mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

end Fisher

end
end LSV.Calibration.CIR
