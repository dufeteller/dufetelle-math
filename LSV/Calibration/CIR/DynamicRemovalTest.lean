/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicEndpoint

/-!
# Removing both cutoffs in the pairing with a smooth logarithmic residual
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

open Chain (area line spanTime row)
variable {c d : ℝ}

open scoped ContDiff
open Chain (Pulse Witness component tested)
variable (i : ℕ) {j : ℕ} {ψ η χ : Field} {L : ℝ}

open LogApprox (slab time price current ht hx)
variable {b e : Field} {l : ℝ}


def responseTest (e : Field) :=
  tested e (time e) (price e) (U.jump n i) (U.flowDelta n i) (U.sourceDelta n i)

theorem smooth_meas (he : ∀ z ∈ slab (Ioo 0 D.T), ContDiffAt ℝ ∞ e z) :
    AEStronglyMeasurable e U.F.prices := by
  have hc : ContinuousOn e (slab (Ioo 0 D.T)) := fun z hz => (he z hz).continuousAt.continuousWithinAt
  have hm : MeasurableSet (slab (Ioo 0 D.T)) := measurable_fst measurableSet_Ioo
  have hh := (hc.aemeasurable (μ := U.F.prices) hm).aestronglyMeasurable
  rwa [Measure.restrict_eq_self_of_ae_mem (U.price_ac.ae_le U.interior_dates)] at hh

theorem residual_test (hw : Integrable U.burden U.law)
    (he : ∀ z ∈ slab (Ioo 0 D.T), ContDiffAt ℝ ∞ e z)
    (hl : 0 ≤ l) (hb : ∀ᵐ z ∂U.law, |e z| ≤ 2*l)
    (hi : Integrable (U.responseTest n i e) U.law) :
    |∫ z, U.responseTest n i e z ∂U.law| ≤
      2*D.T^U.F.m*(2*l*(2*(C P.ν*(3*Bin.K*width P n)))) := by
  have hm := U.smooth_meas he
  have hg : Integrable (fun z => e z * U.flowDelta n i z) U.law :=
    (U.flowDelta_integrable n i hw).bdd_mul (hm.mono_ac U.F.paid_ac) hb
  have hu := SmoothCut.pos P.ν
  have hv := zero_lt_one.trans_le (width_one P n)
  have hk := zero_lt_one.trans_le Bin.K_one
  refine U.transfer_error (a := fun z => e z * U.jump n i z) (by positivity)
    hi hg (hm.mul (U.jump_meas n i).aestronglyMeasurable) ?_ ?_
  · filter_upwards [U.paid_values,hb] with z hz h
    rw [abs_mul]
    exact mul_le_mul h (U.jump_bound n i hz) (abs_nonneg _) (by positivity)
  intro j
  have hp := Gate.edge_pos D.pos j
  have H : Interior D (Gate.edge D.T j) (D.T-Gate.edge D.T j) :=
    ⟨hp,Gate.edge_lt D.pos j,sub_le_self _ hp.le⟩
  have hx := U.global_balance n i hw H (Gate.test_smooth D.pos U.F.m j he)
    (Gate.test_compact D.pos U.F.m j e) (fun _ ht => Gate.test_zero D.pos ht)
  refine Eq.trans (integral_congr_ae ?_) hx
  filter_upwards [U.price_ac.ae_le U.interior_dates] with z hz
  exact (Gate.expand D.pos he (U.jump n i) (U.flowDelta n i) (U.sourceDelta n i)
    U.F.m j hz).symm

end Quadratic.Construction
end
end LSV.Calibration.CIR
