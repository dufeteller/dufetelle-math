/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorCriterion

/-!
# A positive primitive and the normalized product kernel in the observation variables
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


abbrev bump := entropyScalarKernel
def rise (n : ℕ) (x : ℝ) := 2+Compensation.slope n x

theorem rise_smooth (n : ℕ) : ContDiff ℝ ∞ (rise n) :=
  contDiff_const.add (Compensation.slope_smooth n)

theorem rise_range (n : ℕ) (x : ℝ) : rise n x ∈ Icc (1:ℝ) 3 := by
  obtain ⟨hl,hr⟩ := abs_le.mp (Compensation.slope_le n x)
  unfold rise
  constructor <;> linarith

theorem rise_deriv (n : ℕ) (x : ℝ) : HasDerivAt (rise n) (bump n x) x :=
  (Compensation.primitive_has (entropyScalarKernel_smooth n).continuous x).const_add _

theorem width {n : ℕ} (h : bump n (x-y) ≠ 0) : dist x y < (entropyScalarBump n).rOut := by
  have he : x-y ∈ Function.support ((entropyScalarBump n).normed volume) := h
  rwa [(entropyScalarBump n).support_normed_eq,Metric.mem_ball,dist_zero_right,
    ← dist_eq_norm] at he

theorem radius (n : ℕ) : (entropyScalarBump n).rOut ≤ 1 := by
  change 1/((n:ℝ)+1) ≤ 1
  rw [div_le_iff₀ (by positivity)]
  simp

theorem bump_zero (n : ℕ) (h : 1 ≤ dist x y) : bump n (x-y) = 0 :=
  by_contra (fun he => (width he).not_ge ((radius n).trans h))

theorem bump_mass (n : ℕ) (x : ℝ) : (∫ y, bump n (x-y)) = 1 := by
  rw [integral_sub_left_eq_self]
  exact (entropyScalarBump n).integral_normed

theorem bump_int (n : ℕ) (x : ℝ) : Integrable (fun y => bump n (x-y)) := by
  have h := (entropyReflectedTest n x).property
  exact h.1.continuous.integrable_of_hasCompactSupport h.2

abbrev Cell := ℝ × ℝ

def product (n : ℕ) (p z : Cell) :=
  bump n (p.1-z.1) * bump n (p.2-z.2)

theorem product_cont (n : ℕ) : Continuous (Function.uncurry (product n)) := by
  have hh : Continuous (bump n) := (entropyScalarKernel_smooth n).continuous
  unfold Function.uncurry product
  fun_prop

theorem product_nonneg (n : ℕ) (p z : Cell) : 0 ≤ product n p z :=
  mul_nonneg (entropyScalarKernel_nonnegative _ _) (entropyScalarKernel_nonnegative _ _)

theorem product_bound (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ p z, ‖product n p z‖ ≤ K := by
  obtain ⟨A,hA⟩ := (entropyScalarKernel_compact n).exists_bound_of_continuous
    (entropyScalarKernel_smooth n).continuous
  refine ⟨A*A,mul_self_nonneg _,fun p z => ?_⟩
  rw [product,norm_mul]
  exact mul_le_mul (hA _) (hA _) (norm_nonneg _) ((norm_nonneg _).trans (hA 0))

theorem product_close {n : ℕ} {p z : Cell} (hp : product n p z ≠ 0) :
    dist p z < (entropyScalarBump n).rOut := by
  rw [Prod.dist_eq,max_lt_iff]
  exact ⟨width (left_ne_zero_of_mul hp),width (right_ne_zero_of_mul hp)⟩

theorem product_mass (n : ℕ) (p : Cell) :
    (∫ z, product n p z ∂(volume : Measure ℝ).prod volume) = 1 := by
  have hi := (bump_int n p.1).mul_prod (bump_int n p.2)
  erw [integral_prod _ hi]
  simp_rw [integral_const_mul,bump_mass,mul_one,bump_mass]

end InteriorDensity


end
end LSV.Calibration.CIR
