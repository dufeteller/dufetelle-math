/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainIdentity

/-!
# Estimate (49) from the two simultaneous price flux estimates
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

open Morrey (Whole Smoothed err dx)
variable {s C : ℝ} (G : Smoothed D.T U.F.Z.Q U.F.q.q U.J s m C)

open Flux (radius radius_pos radius_le)
open Gain (dual beta eta)
variable (R : Gain.Choice P.ν s m) {B : ℝ} (n j : ℕ)


def gainStep (R : Gain.Choice P.ν s m) (j : ℕ) :=
  √(SmoothCut.C P.ν)*R.priceFee j+R.factorFee j

theorem step_summable : Summable (gainStep (P := P) R) :=
  (R.price_summable.mul_left _).add R.factor_summable

theorem centered_bound (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hb : Budget U.law (U.toll m) B) (hj : j = n ∨ j = n+1) :
    |-2*U.action j - U.center G (R.slot n)| ≤
      gainStep R j * pairCost P μ D.T m C * U.N^dual m := by
  have hn := one_pos.trans_le U.one_le
  have ht := pairCost_pos P μ D.T m C
  have he := radius_pos (R.slot n)
  have hr := radius_pos j
  have hl := Gain.rate_pos P.ν j
  obtain ⟨h₁,h₂⟩ := U.estimate_seventeen G (R.slot n)
  have ha := U.pair_bound j R.horizon.le R.large hi (rpow_pos_of_pos he s) (by positivity)
    h₁ (U.estimate_forty_eight j R.large) (U.J_meas.sub (G.mw _)) (U.gradBase_meas _)
  have hv : ∀ᵐ z ∂U.law, |U.logBase j z + log (U.M z)| ≤
      (Gain.rate P.ν j * radius j^eta P.ν m*√U.N)*(U.normalized j z)^dual m :=
    U.paid_values.mono (fun _ hz => U.estimate_forty_seven j R.large hz)
  have hb' := U.pair_bound j R.horizon.le R.large hi (rpow_pos_of_pos he (s-1)) (by positivity)
    h₂ hv (G.mv _) ((U.logBase_meas _).add U.M_meas.log)
  have hx : √U.N ≤ U.N^dual m := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le U.one_le (Gain.dual_range R.large).1
  have hu := mul_le_mul_of_nonneg_right (R.price_bound hj)
    (show 0 ≤ √(SmoothCut.C P.ν)*U.N^dual m*pairCost P μ D.T m C by positivity)
  have hw := mul_le_mul_of_nonneg_right (R.factor_bound hj)
    (show 0 ≤ U.N^dual m*pairCost P μ D.T m C by positivity)
  have hy := mul_le_mul_of_nonneg_left hx
    (show 0 ≤ radius (R.slot n)^(s-1) * (Gain.rate P.ν j * radius j^eta P.ν m) *
      pairCost P μ D.T m C by positivity)
  rw [U.centered_identity G _ j R.large hb]
  apply (abs_sub _ _).trans
  unfold gainStep
  linarith only [ha,hb',hu,hw,hy]

def gainSteps (R : Gain.Choice P.ν s m) (n : ℕ) :=
  gainStep R (n+1)+gainStep R n

theorem steps_summable : Summable (gainSteps R) :=
  ((summable_nat_add_iff 1).mpr (step_summable R)).add (step_summable R)

include G in
theorem estimate_forty_nine (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hb : Budget U.law (U.toll m) B) :
    |U.action (n+1)-U.action n| ≤ gainSteps R n * pairCost P μ D.T m C * U.N^dual m := by
  have h₁ := U.centered_bound G R n (n+1) hi hb (.inr rfl)
  have h₂ := U.centered_bound G R n n hi hb (.inl rfl)
  have h := (abs_sub _ _).trans (add_le_add h₁ h₂)
  rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  unfold gainSteps
  linarith only [h,abs_nonneg (U.action (n+1)-U.action n)]
end Quadratic.Construction
end
end LSV.Calibration.CIR
