/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.GainPairs

/-!
# Cancellation of the common logarithmic reference between two adjacent scales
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


def center (n : ℕ) := ∫ z, G.V n z * log (U.M z) ∂U.law

theorem centered_identity (hm : 2 < (m:ℝ)) (hb : Budget U.law (U.toll m) B) :
    -2*U.action j - U.center G n =
      (∫ z, (U.J z-G.W n z)*U.gradBase j z ∂U.law) -
        ∫ z, G.V n z*(U.logBase j z+log (U.M z)) ∂U.law := by
  have hJ := U.square_integrable hm one_pos (U.flux_budget hb) U.J_meas
  have hr := U.square_integrable hm (rpow_pos_of_pos (radius_pos n) s)
    (U.estimate_seventeen G n).1 (U.J_meas.sub (G.mw n))
  have hV := U.square_integrable hm (rpow_pos_of_pos (radius_pos n) (s-1))
    (U.estimate_seventeen G n).2 (G.mv n)
  have hW : MemLp (G.W n) 2 U.law := by
    convert hJ.sub hr using 1
    ext z
    simp
  have h₀ := U.logBase_L2 j
  have h₁ := U.gradBase_L2 j
  have hg := U.logBase_derivative j
  have e₁ := U.parts hg (hJ.integrable_mul h₀) ((U.F.paid_score U.score).integrable_mul h₀)
    (hJ.integrable_mul h₁)
  have e₂ := U.flux_parts G n hg (hW.integrable_mul h₀)
    (hV.integrable_mul h₀) (hW.integrable_mul h₁)
  have ai : Integrable (fun z => U.J z*U.gradBase j z) U.law := hJ.integrable_mul h₁
  have bi : Integrable (fun z => G.W n z*U.gradBase j z) U.law := hW.integrable_mul h₁
  have ci : Integrable (fun z => G.V n z*U.logBase j z) U.law := hV.integrable_mul h₀
  have di : Integrable (fun z => G.V n z*log (U.M z)) U.law :=
    hV.integrable_mul (U.h.signed_extraction U.plain U.score).1
  simp only [sub_mul,mul_add]
  rw [integral_sub ai bi,integral_add ci di,e₁,e₂,center,action]
  ring

theorem initial_action (hn : P.ν ≤ m) (hm : 2 < (m:ℝ))
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (hb : Budget U.law (U.toll m) B) :
    |U.action 0| ≤ √(SmoothCut.C P.ν)*pairCost P μ D.T m B*U.N^dual m := by
  have hJ := U.square_integrable hm one_pos (U.flux_budget hb) U.J_meas
  have h₀ := U.logBase_L2 0
  have e := U.parts (U.logBase_derivative 0) (hJ.integrable_mul h₀)
    ((U.F.paid_score U.score).integrable_mul h₀) (hJ.integrable_mul (U.gradBase_L2 0))
  have hh := U.pair_bound 0 hn hm hi one_pos
    (by have := one_pos.trans_le U.one_le; have := radius_pos 0; positivity)
    (U.flux_budget hb) (U.estimate_forty_eight 0 hm) U.J_meas (U.gradBase_meas 0)
  rw [e,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),show radius 0 = 1 by simp [radius],
    one_rpow] at hh
  unfold action
  linarith only [hh,abs_nonneg (∫ z, U.β z*U.logBase 0 z ∂U.law)]
end Quadratic.Construction
end
end LSV.Calibration.CIR
