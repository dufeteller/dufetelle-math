/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorDomination

/-!
# The lower order vertical flux is controlled by the primitive and one weighted moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section


namespace InteriorDensity
open Compensation (space)
open scoped ContDiff
variable {R T c K x y t : ℝ} {u v f g : ℝ → ℝ}

open Compensation (times)
open LSV.Interval (Point)

open Tensor (Regular)
open FirstMoment.Young (coordinate view)
variable {P : Parameters} {D : Market} {a s X Y : ℝ}

namespace Window
variable (W : Window P R)

variable (J : Dynamics D) (n : ℕ) {p : Point} {z : Cell}


theorem tilt_aux {u v d q F H B L M r : ℝ} (ht : 0 ≤ t) (hf : F ∈ Icc (0:ℝ) 1)
    (hh : H ∈ Icc (0:ℝ) 1) (hr : t ≤ r) (hd : t*d^2 ≤ r)
    (hb : |q| ≤ B) (hu : u^2 ≤ L*F) (hv : v^2 ≤ M*H) :
    (t*F*(q*H+v)+t*d*u*H)^2 ≤
      (t*(F*H))*(2*(2*(B^2+M)+L)*r) := by
  have hn := ht.trans hr
  have h₀ : F^2 ≤ F := by nlinarith [hf.1,hf.2]
  have h₁ : H^2 ≤ H := by nlinarith [hh.1,hh.2]
  have h₂ : (q*H)^2 ≤ B^2*H := by
    rw [mul_pow]
    exact mul_le_mul (sq_le_sq.mpr (hb.trans (le_abs_self _))) h₁ (sq_nonneg _) (sq_nonneg _)
  have h₃ : (q*H+v)^2 ≤ (2*(B^2+M))*H := by
    nlinarith only [sq_nonneg (q*H-v),h₂,hv]
  have h₄ : (t*F*(q*H+v))^2 ≤ t*r*F*(2*(B^2+M)*H) := by
    simp only [mul_pow]
    exact mul_le_mul (mul_le_mul (by nlinarith : t^2 ≤ t*r) h₀ (sq_nonneg _)
      (mul_nonneg ht hn)) h₃ (sq_nonneg _) (mul_nonneg (mul_nonneg ht hn) hf.1)
  have h₅ : (t*d*u*H)^2 ≤ t*r*(L*F)*H := by
    simp only [mul_pow]
    have he : t^2*d^2 ≤ t*r := by linarith only [mul_le_mul_of_nonneg_left hd ht]
    exact mul_le_mul (mul_le_mul he hu (sq_nonneg _) (mul_nonneg ht hn)) h₁ (sq_nonneg _)
      (mul_nonneg (mul_nonneg ht hn) ((sq_nonneg _).trans hu))
  nlinarith only [h₄,h₅,sq_nonneg (t*F*(q*H+v)-t*d*u*H)]

theorem tilt_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, J.good p →
      W.tilt J p ^ 2 ≤ W.base p*(C*J.r p) := by
  obtain ⟨B,hB⟩ := W.bound
  have hf := zero_le_one.trans W.f.one
  have hh := zero_le_one.trans W.h.one
  refine ⟨2*(2*(B^2+W.h.C)+W.f.C),by positivity,fun p hp => ?_⟩
  have ht := hp.1.1.le
  have hr := (J.r_bound hp).1
  exact tilt_aux ht (W.f.range _) (W.h.range _)
    (by linarith [mul_nonneg ht (J.an hp)] : p.1 ≤ J.r p)
    (by linarith [mul_le_mul_of_nonneg_left (J.bs hp) ht] : p.1*J.b p ^ 2 ≤ J.r p)
    (show |W.b p.2.2| ≤ B from hB _) (W.f.energy _) (W.h.energy _)

theorem ep (p : Point) (z : Cell) : 0 ≤ e n p z :=
  zero_le_one.trans (rise_range _ _).1

theorem kp (p : Point) (z : Cell) : 0 ≤ k n p z := entropyScalarKernel_nonnegative _ _
theorem jp (P : Parameters) (p : Point) (z : Cell) : 0 ≤ j P n p z :=
  entropyScalarKernel_nonnegative _ _

theorem residual_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) p, J.good p → ∀ z,
      W.residual J n p z ^ 2 ≤ W.U n p z*(gap D*extra J n P C p z) := by
  obtain ⟨L,hl,hL⟩ := W.tilt_bound J
  have hc := gap_pos D
  refine ⟨3*L/gap D,by positivity,fun n p hp z => ?_⟩
  have he : e n p z ^ 2 ≤ e n p z * 3 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (rise_range _ _).2 (ep ..)
  have hu := mul_le_mul (hL p hp) he (sq_nonneg _) ((sq_nonneg _).trans (hL p hp))
  unfold residual U extra
  rw [mul_pow,mul_pow]
  convert mul_le_mul_of_nonneg_right hu (sq_nonneg (j P n p z)) using 1
  field_simp

end Window

end InteriorDensity


end
end LSV.Calibration.CIR
