/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingTest

/-!
# Finite products of the smooth factors for each neighbouring logarithm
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


def logTest (n : ℕ) : Truncated.Test where
  value z := log (U.biased n z)
  dx := U.response n
  measurable := (U.S_meas _).log
  slope := U.response_meas n

def logStep (n : ℕ) : Truncated.Test := (U.logTest (n+1)).sub (U.logTest n)

def windowArg (n i : ℕ) : Truncated.Test :=
  ((U.logTest i).sub (U.logTest n)).sub
    (Truncated.Test.constant (log R.height-log (radius i^R.α)))

def windowTest (n i : ℕ) := (U.windowArg R n i).apply Truncated.clip clip_smooth

def kept (n : ℕ) : ℕ → Truncated.Test
  | 0 => U.logStep n
  | i+1 => (kept n i).mul (U.windowTest R n (n+i+1))

def discarded (n i : ℕ) := (U.kept R n i).sub (U.kept R n (i+1))

theorem logTest_good (hw : Integrable U.burden U.law) : (U.logTest n).Good D.T :=
  U.log_biased n hw

theorem kept_good (hw : Integrable U.burden U.law) : (U.kept R n i).Good D.T := by
  induction i with
  | zero => exact (U.logTest_good (n+1) hw).sub (U.logTest_good n hw)
  | succ i ih =>
    rw [kept]
    exact ih.mul ((((U.logTest_good (n+i+1) hw).sub (U.logTest_good n hw)).sub
      (Truncated.Test.good_const (log R.height-log (radius (n+i+1)^R.α)))).apply clip_smooth)

theorem discarded_good (hw : Integrable U.burden U.law) :
    (U.discarded R n i).Good D.T :=
  (U.kept_good R n i hw).sub (U.kept_good R n (i+1) hw)

theorem logTest_difference (hz : U.Values z) :
    (U.logTest i).value z - (U.logTest n).value z = log (U.layer i z/U.layer n z) := by
  have hm : 0 < U.M z := Physical.mean_pos _ _
  simp only [logTest,U.biased_eq _ hz.fibre]
  rw [← log_div (div_pos (U.layer_bounds i hz).1.1 hm).ne'
    (div_pos (U.layer_bounds n hz).1.1 hm).ne',div_div_div_cancel_right₀ hm.ne']

theorem logStep_value (hz : U.Values z) :
    (U.logStep n).value z = U.logCorrection n z := by
  rw [U.logCorrection_eq n hz]
  exact U.logTest_difference n (n+1) hz

theorem windowArg_eq (hz : U.Values z) :
    (U.windowArg R n i).value z =
      log (radius i^R.α*U.layer i z) - log (R.height*U.layer n z) := by
  have hi := (U.layer_bounds i hz).1.1
  have hn := (U.layer_bounds n hz).1.1
  have hr := rpow_pos_of_pos (radius_pos i) R.α
  change (U.logTest i).value z - (U.logTest n).value z -
    (log R.height-log (radius i^R.α)) = _
  rw [U.logTest_difference n i hz,log_div hi.ne' hn.ne',log_mul hr.ne' hi.ne',
    log_mul R.height_pos.ne' hn.ne']
  ring

theorem test_low (hz : U.Values z) (h : radius i^R.α*U.layer i z < R.height*U.layer n z) :
    (U.windowTest R n i).value z = 1 ∧ (U.windowTest R n i).dx z = 0 := by
  have hh : (U.windowArg R n i).value z < 0 := by
    rw [U.windowArg_eq R n i hz]
    exact sub_neg.mpr (log_lt_log
      (mul_pos (rpow_pos_of_pos (radius_pos i) _) (U.layer_bounds i hz).1.1) h)
  obtain ⟨hl,hd⟩ := Truncated.clip_low hh
  exact ⟨hl,by simp only [windowTest,Truncated.Test.apply,hd,zero_mul]⟩

theorem test_high (hz : U.Values z) (h : 2*R.height*U.layer n z < radius i^R.α*U.layer i z) :
    (U.windowTest R n i).value z = 0 ∧ (U.windowTest R n i).dx z = 0 := by
  have hn := mul_pos R.height_pos (U.layer_bounds n hz).1.1
  rw [mul_assoc] at h
  have hh : log 2 < (U.windowArg R n i).value z := by
    rw [U.windowArg_eq R n i hz,lt_sub_iff_add_lt,← log_mul two_pos.ne' hn.ne']
    exact log_lt_log (mul_pos two_pos hn) h
  obtain ⟨hl,hd⟩ := Truncated.clip_high hh
  exact ⟨hl,by simp only [windowTest,Truncated.Test.apply,hd,zero_mul]⟩
end Quadratic.Construction
end
end LSV.Calibration.CIR
