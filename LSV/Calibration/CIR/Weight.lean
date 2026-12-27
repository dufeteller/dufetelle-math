/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.RadiusEnvelope

/-!
# Boundary weight derivatives and uniform estimates
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Mode
variable (m : Mode) {y : ℝ}

def first : Mode → ℝ → ℝ
  | weighted => fun z => 1/(1+z)^2
  | plain => fun _ => 0

def second : Mode → ℝ → ℝ
  | weighted => fun z => -2/(1+z)^3
  | plain => fun _ => 0

theorem derivative (hy : 0 < y) : HasDerivAt m.w (m.first y) y := by
  cases m with
  | plain => exact hasDerivAt_const _ _
  | weighted =>
    have hd := (hasDerivAt_id' y).div ((hasDerivAt_id' y).const_add (1:ℝ))
      (show 1+y ≠ 0 by positivity)
    convert hd using 1
    · rfl
    unfold first
    ring

theorem derivative₂ (hy : 0 < y) : HasDerivAt m.first (m.second y) y := by
  cases m with
  | plain => exact hasDerivAt_const _ _
  | weighted =>
    have hd := (hasDerivAt_const y (1:ℝ)).div (((hasDerivAt_id' y).const_add (1:ℝ)).pow 2)
      (show (1+y)^2 ≠ 0 by positivity)
    convert hd using 1
    · rfl
    unfold second
    norm_num
    field_simp

theorem first_bounds (hy : 0 < y) : 0 ≤ m.first y ∧ m.first y ≤ 1 ∧ y*m.first y ≤ m.w y := by
  cases m with
  | plain => simp [w,first]
  | weighted =>
    rw [first,w]
    have hp : 0 < 1+y := by positivity
    refine ⟨by positivity,?_,?_⟩
    · exact div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
    field_simp
    linarith

theorem second_bounds (hy : 0 < y) : |m.second y| ≤ 2 ∧ |y*m.second y| ≤ 2 := by
  cases m with
  | plain => simp [second]
  | weighted =>
    rw [second,abs_mul,abs_of_pos hy,abs_div,abs_of_pos (by positivity : 0 < (1+y)^3),
      abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_div_assoc]
    have hp : 0 < 1+y := by positivity
    have hh : 1+y ≤ (1+y)^3 := le_self_pow₀ (by linarith) (by decide)
    constructor <;> rw [div_le_iff₀ (by positivity : 0 < (1+y)^3)] <;> linarith

theorem first_growth : m.Growth m.first :=
  Growth.bounded (by cases m <;> unfold first <;> fun_prop)
    (K := 1) (fun _ hy => by rw [abs_of_nonneg (m.first_bounds hy).1]; exact (m.first_bounds hy).2.1)

theorem second_growth : m.Growth m.second :=
  Growth.bounded (by cases m <;> unfold second <;> fun_prop)
    (K := 2) (fun _ hy => (m.second_bounds hy).1)

end Mode

end
end LSV.Calibration.CIR
