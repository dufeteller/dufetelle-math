/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.LocalisedCoefficients

/-!
# Recovering the variations and flux from the spatial tests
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

variable (v : ℕ → ℝ)

variable (a : ℕ)


variable (f : ℕ → Field)

theorem weightedPartial_value (hz : U.Values z) :
    (U.weightedPartial R (fun j => f j z) n a i).value z =
      U.layer a z * U.dKept R n i f z := by
  unfold dKept
  induction i with
  | zero =>
    simp only [weightedPartial,Truncated.Test.sub,U.weightedDir_value _ _ _ hz,keptPartial,logDir]
    ring
  | succ i ih =>
    rw [weightedPartial,keptPartial]
    simp only [Truncated.Test.plus,Truncated.Test.mul,weightedCut,Truncated.Test.sub,
      U.weightedDir_value _ _ _ hz,windowPartial,Truncated.Test.clipSlope,
      Truncated.Test.apply,ih,logDir]
    ring

theorem diffMass_value (hz : U.Values z) :
    (U.diffMass R n i (fun j => f j z)).value z = U.carried R n i f z := by
  simp only [diffMass,Truncated.Test.plus,Truncated.Test.mul,Truncated.Test.constant,
    U.weightedPartial_value R n i _ f hz,carried]

theorem diffIncrement_value (hz : U.Values z) :
    (U.diffIncrement R n i (fun j => f j z)).value z = U.transported R n i f z := by
  by_cases h : i = 0 <;>
    simp only [diffIncrement,Truncated.Test.sub,h,ite_true,ite_false,Truncated.Test.constant,
      U.diffMass_value R n _ f hz,transported]

theorem weightedCut_zero (hz : U.Values z)
    (hh : 2*R.height*U.layer n z < radius i^R.α*U.layer i z) :
    (U.weightedCut R n i v a).value z = 0 ∧ (U.weightedCut R n i v a).dx z = 0 := by
  have hn := mul_pos R.height_pos (U.layer_bounds n hz).1.1
  rw [mul_assoc] at hh
  have ht : log 2 < (U.windowArg R n i).value z := by
    rw [U.windowArg_eq R n i hz,lt_sub_iff_add_lt,← log_mul two_pos.ne' hn.ne']
    exact log_lt_log (mul_pos two_pos hn) hh
  simp only [weightedCut,Truncated.Test.mul,Truncated.Test.clipSlope,Truncated.Test.apply,
    (Truncated.clip_high ht).2,Truncated.clip_above ht,zero_mul,add_zero,true_and]

theorem weightedPartial_off (hz : U.Values z) (hj : n ≤ j) (hi : j ≤ n+i)
    (hh : 2*R.height*U.layer n z < radius j^R.α*U.layer j z) :
    (U.weightedPartial R v n a i).dx z = 0 ∧ (U.weightedPartial R v n a i).value z = 0 := by
  have hd : n ≠ j := by
    rintro rfl
    have hu := mul_le_of_le_one_left (U.layer_bounds n hz).1.1.le
      (rpow_le_one (radius_pos n).le (radius_le n) R.α_pos.le)
    exact (not_le_of_gt hh) (hu.trans (le_mul_of_one_le_left
      (U.layer_bounds n hz).1.1.le (by linarith [R.height_one])))
  induction i with
  | zero => omega
  | succ i ih =>
    rcases eq_or_ne j (n+i+1) with rfl|h
    · obtain ⟨h₁,h₂⟩ := U.test_high R n _ hz hh
      obtain ⟨h₃,h₄⟩ := U.weightedCut_zero R n _ v a hz hh
      simp only [weightedPartial,Truncated.Test.plus,Truncated.Test.mul,h₁,h₂,h₃,h₄,mul_zero,
        add_zero,true_and]
    obtain ⟨h₁,h₂⟩ := ih (by omega)
    obtain ⟨h₃,h₄⟩ := U.inactive R n i hz hj (by omega) hh
    simp only [weightedPartial,Truncated.Test.plus,Truncated.Test.mul,h₁,h₂,h₃,h₄,zero_mul,
      add_zero,true_and]
end Quadratic.Construction
end
end LSV.Calibration.CIR
