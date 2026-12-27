/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FluxCharge

/-!
# A price section of the dyadic flux approximation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open LSV.Interval (SectionDerivative PriceDensity)
namespace Flux
variable {p s ε H : ℝ} {μ : Measure ℝ} {J U V : ℝ → ℝ} {n j : ℕ}


def error (s : ℝ) (n : ℕ) (J U : ℝ → ℝ) (x : ℝ) := (J x-U x)/radius n^s
def slope (s : ℝ) (n : ℕ) (V : ℝ → ℝ) (x : ℝ) := V x/radius n^(s-1)
def amount (p s : ℝ) (n : ℕ) (μ : Measure ℝ) (J U V : ℝ → ℝ) :=
  (∫ x, |error s n J U x|^p ∂μ) + (∫ x, slope s n V x^2 ∂μ)
def moment (p : ℝ) (μ : Measure ℝ) (J : ℝ → ℝ) := ∫ x, |J x|^p ∂μ

theorem amount_nonneg : 0 ≤ amount p s n μ J U V :=
  add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => sq_nonneg _)

theorem moment_nonneg : 0 ≤ moment p μ J :=
  integral_nonneg fun _ => by positivity

structure Block (p s : ℝ) (n : ℕ) (μ : Measure ℝ) (J U V : ℝ → ℝ) : Prop where
  flux : Integrable U μ
  derivative : Integrable V μ
  residual : Integrable (fun x => |error s n J U x|^p) μ
  square : Integrable (fun x => slope s n V x^2) μ
  parts : ∀ {f g : ℝ → ℝ}, SectionDerivative univ f g →
    Integrable (fun x => U x*f x) μ → Integrable (fun x => V x*f x) μ →
    Integrable (fun x => U x*g x) μ →
    (∫ x, U x*g x ∂μ) = -(∫ x, V x*f x ∂μ)

theorem Block.zero (s : ℝ) (hi : Integrable (fun x => |J x|^p) μ) :
    Block p s 0 μ J 0 0 := by
  refine ⟨integrable_zero _ _ _,integrable_zero _ _ _,?_,?_,?_⟩
  · simpa [error,radius] using hi
  · simp [slope]
  intro f g _ _ _ _
  simp

theorem zero_amount (s : ℝ) : amount p s 0 μ J 0 0 = moment p μ J := by
  simp [amount,error,slope,radius,moment]

theorem charge_integral {E : ℝ → ℝ} (hi : Integrable E μ) (b : Block p s n μ J U V)
    (H ε : ℝ) :
    Integrable (fun x => charge p H ε (E x) (error s n J U x) (slope s n V x)) μ ∧
    (∫ x, charge p H ε (E x) (error s n J U x) (slope s n V x) ∂μ) ≤
      ε*(2*H+5)*(∫ x, E x ∂μ) +
      (|2*ε/ε^p| + |1/ε|)*amount p s n μ J U V := by
  have ha := hi.const_mul (ε*(2*H+5))
  have hb := b.residual.const_mul (2*ε/ε^p)
  have hc := b.square.const_mul (1/ε)
  refine ⟨(ha.fun_add hb).fun_add hc,?_⟩
  unfold charge amount
  rw [integral_add (ha.fun_add hb) hc,integral_add ha hb,integral_const_mul,
    integral_const_mul,integral_const_mul,add_assoc]
  apply add_le_add le_rfl
  rw [mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (integral_nonneg fun _ => by positivity))
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (integral_nonneg fun _ => sq_nonneg _))

end Flux

end
end LSV.Calibration.CIR
