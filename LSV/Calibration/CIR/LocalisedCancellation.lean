/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedDirection

/-!
# Cancellations in the variation of neighbouring masses and of the last window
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
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

open Flux (radius radius_pos radius_le radius_limit)
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)

open SmoothCut (C)

variable (f : ℕ → Field)


theorem difference_pair (hz : U.Values z) {w : ℝ} (hh : U.layer (n+1) z * |w| ≤ H) :
    |(U.layer (n+1) z-U.layer n z)*w| ≤ relativeFee P*U.movementCut n z*H := by
  have hp := (U.layer_bounds (n+1) hz).1.1
  have hi := (U.movement_le n (z := z)).1
  have ht := relativeFee_pos P
  have he := (div_le_iff₀ hp).mp (U.estimate_sixty_nine n hz)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans (by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hh (by positivity))

theorem variation_initial (hz : U.Values z) (hf : U.directionBound n 0 f H z) :
    |U.transported R n 0 f z| ≤ |f (n+1) z-f n z| +
      2*(relativeFee P*U.movementCut n z)*(directionFee P 0*H) := by
  have he : |f (n+1) z| ≤ H := U.direction_end n 0 f hz hf
  have hh := (abs_nonneg _).trans he
  have ha := U.direction_log n 0 f hz hf (j := n) le_rfl (by omega)
  rw [le_div_iff₀' (U.layer_bounds (n+1) hz).1.1] at ha
  have hu := directionFee_bounds P 0
  have hv := U.difference_pair n hz (ha.trans (le_mul_of_one_le_left hh hu.1))
  have hs := mul_le_mul (U.logStep_relative R n hz) he (abs_nonneg _)
    (le_trans (abs_nonneg _) (U.logStep_relative R n hz))
  have ht := mul_le_mul_of_nonneg_right hu.2.1 (mul_nonneg
    (mul_nonneg (relativeFee_pos P).le (U.movement_le n (z := z)).1) hh)
  rw [U.transported_initial R n f hz]
  apply (abs_sub _ _).trans
  apply (add_le_add (abs_add_le ..) hv).trans
  rw [abs_mul]
  linarith only [hs,ht]

theorem variation_window (hz : U.Values z) (hf : U.directionBound n i f H z) :
    |f (n+i+1) z*(U.discarded R n i).value z +
      U.layer (n+i+1) z*(U.dKept R n i f z-U.dKept R n (i+1) f z)| ≤
        4*((1+√R.mark)*U.movementCut (n+i) z)*(directionFee P i*H) := by
  have he := U.direction_end n i f hz hf
  have hh := (abs_nonneg _).trans he
  have hu := directionFee_bounds P i
  have hd := zero_lt_one.trans_le hu.1
  have hm := (U.movement_le (n+i) (z := z)).1
  by_cases ha : z ∉ U.crossingSet R n (n+i+1)
  · rw [(U.discarded_support R n i hz ha).1,dKept,dKept,U.partial_stable R n i _ hz ha,
      sub_self,mul_zero,mul_zero,add_zero,abs_zero]
    positivity
  have h₀ := mul_le_mul_of_nonneg_right (U.movement_floor R n i hz (not_not.mp ha))
    (mul_nonneg hd.le hh)
  have h₁ := mul_le_mul he (U.discarded_le R n i hz) (abs_nonneg _) hh
  have h₂ := mul_le_mul_of_nonneg_right hu.2.1 hh
  have hl := (U.layer_bounds (n+i+1) hz).1.1
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hl]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left (abs_sub _ _) hl.le)).trans ?_
  rw [mul_add]
  linarith only [h₀,h₂,U.direction_kept R n i f hz hf (Nat.le_succ i),
    U.direction_kept R n i f hz hf (le_refl (i+1))]
end Quadratic.Construction
end
end LSV.Calibration.CIR
