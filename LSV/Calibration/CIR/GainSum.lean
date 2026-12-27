/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainIncrement

/-!
# Absolute bound by a sublinear power of the energy, uniformly over regularizations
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


def sumCost (R : Gain.Choice P.ν s m) (μ : ProbabilityMeasure (ℝ × ℝ)) (T B C : ℝ) :=
  √(SmoothCut.C P.ν)*pairCost P μ T m B+
    (∑' j, gainSteps R j)*pairCost P μ T m C

include G in
theorem signed_sublinear (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hb : Budget U.law (U.toll m) B) :
    |U.signed| ≤ sumCost R μ D.T B C * U.N^dual m := by
  have hh (i : ℕ) : |U.action i| ≤
      (√(SmoothCut.C P.ν)*pairCost P μ D.T m B+
        (∑ j ∈ Finset.range i, gainSteps R j)*pairCost P μ D.T m C)*U.N^dual m := by
    induction i with
    | zero =>
      simpa using U.initial_action R.horizon.le R.large hi hb
    | succ i ih =>
      have he := U.estimate_forty_nine G R i hi hb
      have ha := abs_add_le (U.action (i+1)-U.action i) (U.action i)
      rw [sub_add_cancel] at ha
      rw [Finset.sum_range_succ]
      linarith only [he,ih,ha]
  have ht := (steps_summable R).hasSum.tendsto_sum_nat
  have hu := ((ht.mul_const (pairCost P μ D.T m C)).const_add
    (√(SmoothCut.C P.ν)*pairCost P μ D.T m B)).mul_const (U.N^dual m)
  have he := le_of_tendsto_of_tendsto' (U.action_limit hi).abs hu hh
  rwa [abs_neg] at he

theorem uniform_absorption (R : Gain.Choice P.ν s m) (μ : ProbabilityMeasure (ℝ × ℝ))
    (T B C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ N ≥ (1:ℝ), sumCost R μ T B C * N^dual m ≤ ε*N+K := by
  let c := sumCost R μ T B C
  have hc : 0 < |c|+1 := by positivity
  obtain ⟨K,_,hk⟩ := sublinear (Gain.dual_pos R.large) (Gain.dual_range R.large).2 hc hε
  refine ⟨K,fun N hN => ?_⟩
  have ha := mul_le_mul_of_nonneg_right ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one))
    (rpow_nonneg (one_pos.trans_le hN).le (dual m))
  exact ha.trans ((hk N hN).trans (by linarith))

end Quadratic.Construction
end
end LSV.Calibration.CIR
