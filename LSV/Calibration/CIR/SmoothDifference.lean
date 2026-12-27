/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmoothAverage

/-!
# The two estimates (10.4), including the coarsest scale
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace SmoothCut
variable {ν r y x : ℝ}

open Flux (radius radius_pos radius_le radius_limit)

variable (Q : Profile ν) (n : ℕ)


theorem compare {i j : ℕ} {a : ℝ} (h : ∀ y > 0, θ ν i y ≤ a*θ ν j y) :
    L Q i ≤ a*L Q j := by
  rw [L,L,← integral_const_mul]
  refine integral_mono_ae (L_int Q i) ((L_int Q j).const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h y hy) (Q.u_nonneg hy)

theorem L_comparable :
    L Q (n+1) ≤ 18*C ν*L Q n ∧ L Q n ≤ 18*C ν*L Q (n+1) :=
  ⟨compare Q fun _ hy => (comparable Q.positive n hy).1,
   compare Q fun _ hy => (comparable Q.positive n hy).2⟩

theorem L_reference :
    L Q 0 ≤ 3*L Q n ∧ L Q n ≤ 3*C ν/radius n*L Q 0 :=
  ⟨compare Q fun _ hy => (reference Q.positive n hy).1,
   compare Q fun _ hy => (reference Q.positive n hy).2⟩

theorem L_limit : Tendsto (L Q) atTop (𝓝 1) := by
  have hi : Integrable Q.u ray := Q.density
  rw [← show (∫ y, Q.u y ∂ray) = 1 from Q.mass]
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (L_int Q n).aestronglyMeasurable) (hi.const_mul (C ν)) (fun k => ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hh := (level_bounds Q.positive k hy).1
    rw [Real.norm_of_nonneg (mul_nonneg hh.1 (Q.u_nonneg hy))]
    exact mul_le_mul_of_nonneg_right hh.2 (Q.u_nonneg hy)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  simpa only [one_mul] using (limit ν hy).mul_const (Q.u y)

theorem consecutive :
    (L Q (n+1)-L Q n)^2 ≤ 4*(C ν^2+2/ν^2)*radius n*(1+Q.I)*U Q n := by
  have hi : 0 ≤ Q.I := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => Q.cost_nonneg hy)
  have hn := Q.positive
  have hr := radius_pos n
  have hu := (U_bounds Q (n+1)).1
  have hh : |1-L Q (n+1)|^2 ≤ (C ν^2+2/ν^2)*radius n*(1+Q.I)*U Q n := by
    refine (L_control Q (n+1)).trans ?_
    have hp := radius_pos (n+1)
    gcongr
    · rw [next]; linarith
    exact U_decrease Q n
  have hk := L_control Q n
  rw [sq_abs] at hh hk
  nlinarith only [hh,hk,sq_nonneg (2-L Q (n+1)-L Q n)]

theorem relative :
    |L Q (n+1)-L Q n| ≤ 36*C ν*U Q n*L Q n := by
  have hc := one_le ν
  have hp := pos ν
  have hu := (U_bounds Q n).1
  have hl := (L_bounds Q n).1
  rcases le_total (U Q n) (1/2) with h|h
  · have hh : 1/2 ≤ L Q n := by linarith [(L_close Q n).2]
    calc
      _ ≤ |1-L Q n| + |1-L Q (n+1)| := by
        rw [show L Q (n+1)-L Q n = (1-L Q n)-(1-L Q (n+1)) by ring]
        exact abs_sub _ _
      _ ≤ C ν * U Q n + C ν * U Q n :=
        add_le_add (L_close Q n).1 ((L_close Q (n+1)).1.trans
          (mul_le_mul_of_nonneg_left (U_decrease Q n) hp.le))
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hp.le hu),mul_nonneg hp.le hu]
  have ht := mul_le_mul_of_nonneg_right h (mul_nonneg hp.le hl)
  exact abs_le.mpr ⟨by linarith [ht,(L_bounds Q (n+1)).1,mul_le_mul_of_nonneg_right hc hl,hl],
    by linarith [ht,(L_comparable Q n).1,hl]⟩

theorem estimate_four :
    |L Q (n+1)-L Q n| ≤ 2*√(C ν^2+2/ν^2)*√(radius n*(1+Q.I)*U Q n) ∧
    |L Q (n+1)-L Q n| ≤ 36*C ν*U Q n*L Q n := by
  have hi : 0 ≤ Q.I := integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hy => Q.cost_nonneg hy)
  have hu := (U_bounds Q n).1
  have hr := radius_pos n
  refine ⟨le_of_sq_le_sq ?_ (by positivity),relative Q n⟩
  rw [sq_abs,mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  exact (consecutive Q n).trans_eq (by ring)

end SmoothCut
end
end LSV.Calibration.CIR
