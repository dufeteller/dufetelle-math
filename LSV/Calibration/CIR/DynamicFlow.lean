/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicMixed

/-!
# The normalized flux of (10.5) and its estimate in (10.6)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  (U : Construction D P μ m) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
open SmoothCut (θ C window)
variable (n : ℕ)


def coefficient (P : Parameters) (u : ℝ) := 1+|u|+P.σ*√u
def corr (D : Market) (P : Parameters) (z : ℝ × ℝ) := D.ρ z*P.σ*√(D.a z)
def flow (z : ℝ × ℝ) :=
  U.J z/2 * U.Z n z + D.a z/2 * U.turn n z - corr D P z * (U.mix n z/√(U.M z))

theorem flow_meas : Measurable (U.flow n) :=
  (((U.J_meas.div_const 2).mul (U.S_meas _)).add
    ((D.H.measurable.div_const 2).mul (U.turn_meas _))).sub
    (((D.measurable.mul_const P.σ).mul D.H.measurable.sqrt).mul
      ((U.mix_meas n).div U.M_meas.sqrt))

theorem coefficient_one (P : Parameters) (u : ℝ) : 1 ≤ coefficient P u :=
  (le_add_of_nonneg_right (abs_nonneg _)).trans
    (le_add_of_nonneg_right (mul_nonneg P.hs.le (sqrt_nonneg _)))

theorem coefficient_bounds (D : Market) (P : Parameters) (ht : z.1 ∈ Ioc 0 D.T) :
    |D.a z/2| ≤ coefficient P D.H.hi ∧ |corr D P z| ≤ coefficient P D.H.hi := by
  have hh : D.a z ∈ Icc D.H.lo D.H.hi := D.H.bounds _ (Ioc_subset_Icc_self ht) _
  have hp := D.H.positive.trans_le hh.1
  have he : |D.ρ z| ≤ 1 := (D.bound _ (Ioc_subset_Icc_self ht) _).trans D.strict.le
  have hs := P.hs
  have hx : 0 ≤ P.σ*√D.H.hi := by positivity
  unfold coefficient
  constructor
  · rw [abs_of_pos (half_pos hp)]
    linarith [hh.2,le_abs_self D.H.hi]
  rw [corr,abs_mul,abs_mul,abs_of_pos hs,abs_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_mul (mul_le_of_le_one_left hs.le he) (sqrt_le_sqrt hh.2)
    (sqrt_nonneg _) hs.le).trans (le_add_of_nonneg_left (by positivity))

theorem flow_bound {a : ℝ} (ht : z.1 ∈ Ioc 0 D.T) :
    |U.flow n z - U.J z/2*a| ≤ coefficient P D.H.hi *
      (|U.J z| * |U.Z n z-a| + |U.turn n z| + |U.mix n z|/√(U.M z)) := by
  obtain ⟨hl,hu⟩ := coefficient_bounds D P ht
  have hh := coefficient_one P D.H.hi
  have hm := sqrt_nonneg (U.M z)
  rw [flow,show ∀ x y v w : ℝ, x*y+v-w-x*a = x*(y-a)+v-w from by intros;ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [mul_add,mul_add,abs_mul,abs_mul,abs_mul,abs_div,abs_div (U.mix n z),abs_of_nonneg hm,
    abs_of_pos (by norm_num : (0:ℝ) < 2),← mul_assoc]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hl (abs_nonneg _))) (mul_le_mul_of_nonneg_right hu (by positivity))
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans (le_mul_of_one_le_left (abs_nonneg _) hh)

theorem flow_six : ∀ᵐ z ∂U.law,
    |U.flow n z| ≤ coefficient P D.H.hi * (3*C P.ν) *
      (|U.J z| + √(radius n*U.biased n z*U.X z) + U.layer n z/√(U.M z)) := by
  filter_upwards [U.paid_values,U.turn_bounds n,U.F.paid_ac.ae_le U.F.price_dates] with z hz ht hs
  have hc := SmoothCut.pos P.ν
  have he := U.flow_bound n (a := 0) hs
  rw [mul_zero,sub_zero,sub_zero] at he
  refine he.trans ?_
  have h₁ := U.Z_bounds n hz.fibre
  have h₂ := (U.cross_bounds n hz.fibre).2.2
  rw [mul_assoc (coefficient ..),mul_add (3*C P.ν),mul_add (3*C P.ν),
    ← mul_div_assoc,mul_comm (3*C P.ν) |U.J z|,abs_of_nonneg h₁.1]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (by linarith [h₁.2]) (abs_nonneg _)) ht.2)
      (div_le_div_of_nonneg_right h₂ (sqrt_nonneg _)))
    (zero_le_one.trans (coefficient_one P _))

end Quadratic.Construction
end
end LSV.Calibration.CIR
