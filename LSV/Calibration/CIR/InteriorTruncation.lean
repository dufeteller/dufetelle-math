/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.InteriorSplit

/-!
# Endpoint and price cutoffs chosen before the mollification radius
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

open InteriorFlow
variable {f g : Field}

variable {N k : ℕ} {r : ℝ}

open LogApprox (clock)

variable (A : Gate.Room D.T j c d) {ε : ℝ} {Q : Field}

variable {w : ℝ} (s : Dynamic.Tuning p w (decay P)) {B H : ℝ}


def localPart (j : ℕ) := trim D.T j (fun z => U.β z*U.jump n i z)
def extraFlux (j : ℕ) (e : Field) (z : ℝ × ℝ) :=
  Gate.spill D.T j z*(e z*U.flowDelta n i z)

structure Truncation (l : ℝ) (j : ℕ) : Prop where
  paid : Integrable (U.localPart n i j) U.law
  error : |(∫ z, U.localPart n i j z ∂U.law) - U.part n i| ≤ l
  flux : ∀ e : Field, ContDiff ℝ ∞ e → (∀ z, |e z| ≤ 2*l) →
    Integrable (U.extraFlux n i j e) U.law ∧ |∫ z, U.extraFlux n i j e z ∂U.law| ≤ l

theorem truncation (hw : Integrable U.burden U.law) (hl : 0 < l) :
    ∃ j, U.Truncation n i l j := by
  obtain ⟨hb,hc⟩ := Gate.limit U.interior_dates (U.part_int n i) (g := fun _ => 0) (by simp)
  simp only [Gate.inside,mul_zero,sub_zero] at hc
  obtain ⟨M,hM,hm⟩ := Gate.space_bound
  have hh : Tendsto (fun j => (M*radius j)*(2*l)*
      (∫ z, ‖U.flowDelta n i z‖ ∂U.law)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using ((radius_limit.const_mul M).mul_const (2*l)).mul_const
      (∫ z, ‖U.flowDelta n i z‖ ∂U.law)
  obtain ⟨j,hj,hj'⟩ := ((Metric.tendsto_nhds.mp hc _ hl).and (hh.eventually (gt_mem_nhds hl))).exists
  rw [Real.dist_eq] at hj
  refine ⟨j,(hb j).congr (ae_of_all _ fun z => by simp [Gate.inside,localPart,trim]),hj.le,?_⟩
  intro e he hv
  have hi := U.flowDelta_integrable n i hw
  have hp := radius_pos j
  have ha := hi.norm.const_mul (M*radius j*(2*l))
  have hu : ∀ᵐ z ∂U.law, ‖U.extraFlux n i j e z‖ ≤ (M*radius j*(2*l))*‖U.flowDelta n i z‖ := by
    refine ae_of_all _ fun z => ?_
    rw [extraFlux,norm_mul,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (Gate.spill_bound hm ..) (hv z)
      (norm_nonneg _) (by positivity)) (norm_nonneg _)
  refine ⟨ha.mono' ((Gate.spill_meas ..).mul (he.continuous.measurable.mul
    (U.flowDelta_meas n i))).aestronglyMeasurable hu,?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le ha hu).trans ((integral_const_mul _ _).le.trans hj'.le)
end Quadratic.Construction
end
end LSV.Calibration.CIR
