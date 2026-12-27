/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassGlobal

/-!
# Control of score, time and spatial cutoff errors at fixed indices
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
variable {b H B : ℝ} {k : ℝ≥0}

open Truncated (Orders)
variable (R : Orders P.ν b) {j : ℕ}

variable (n i : ℕ)

open Truncated (clip clip_smooth)

open Truncated (surplus)

open SmoothCut (C)


open Chain (area line spanTime row tested)
open scoped ContDiff
open LogApprox (slab time price current ht hx clock)
open InteriorFlow
variable {c d l δ ε J : ℝ} {a e f g Q ψ : Field}
variable {N : ℕ} (A : Gate.Room D.T j c d)

def trimmedError (j : ℕ) (Q : Field) (z : ℝ × ℝ) :=
  Gate.keep D.T j z*(rate Q z-U.β z)*U.increment R n i z

def MassAccurate (l : ℝ) (j : ℕ) (Q : Field) :=
  Integrable (U.trimmedError R n i j Q) U.law ∧ |∫ z, U.trimmedError R n i j Q z ∂U.law| ≤ l

include A in
theorem mass_accurate (hl : 0 < l) :
    ∀ᶠ k : ℕ in atTop, U.MassAccurate R n i l j (U.smoothQ c d k) := by
  have hr : 0 < 2*movingCap P := mul_pos two_pos (movingCap_pos P)
  filter_upwards [U.loss_small A (div_pos hl hr)] with k h
  have hm := (lsvMollify_smooth k _ (U.qClip_int (room_interior A))).continuous.measurable
  have hg : Measurable (U.trimmedError R n i j (U.smoothQ c d k)) :=
    ((Gate.keep_meas D.T j).mul ((rate_meas _ hm).sub U.score.measurable)).mul (U.increment_meas R n i)
  have hh := h.scale hr.le
  rw [mul_div_cancel₀ _ hr.ne'] at hh
  apply hh.dominate hg.aestronglyMeasurable
  filter_upwards [U.paid_values] with z hz
  rw [trimmedError,abs_mul,mul_comm (2*movingCap P)]
  exact mul_le_mul_of_nonneg_left (U.increment_bound R n i hz) (abs_nonneg _)

def trimmedPair (j : ℕ) := trim D.T j (fun z => U.β z*U.increment R n i z)
def trimmedFlux (j : ℕ) (e : Field) (z : ℝ × ℝ) :=
  Gate.spill D.T j z*(e z*U.massFlux R n i z)

structure Trimming (l : ℝ) (j : ℕ) : Prop where
  paid : Integrable (U.trimmedPair R n i j) U.law
  error : |(∫ z, U.trimmedPair R n i j z ∂U.law) - U.localPair R n i| ≤ l
  flux : ∀ e : Field, ContDiff ℝ ∞ e → (∀ z, |e z| ≤ 2*l) →
    Integrable (U.trimmedFlux R n i j e) U.law ∧ |∫ z, U.trimmedFlux R n i j e z ∂U.law| ≤ l

theorem trimming (hi : Integrable (U.massFlux R n i) U.law) (hl : 0 < l) :
    ∃ j, U.Trimming R n i l j := by
  obtain ⟨hb,hc⟩ := Gate.limit U.interior_dates (U.localPair_int R n i) (g := fun _ => 0) (by simp)
  simp only [Gate.inside,mul_zero,sub_zero] at hc
  obtain ⟨M,hM,hm⟩ := Gate.space_bound
  have hh : Tendsto (fun j => (M*radius j)*(2*l)*
      (∫ z, ‖U.massFlux R n i z‖ ∂U.law)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using ((radius_limit.const_mul M).mul_const (2*l)).mul_const
      (∫ z, ‖U.massFlux R n i z‖ ∂U.law)
  obtain ⟨j,hj,hj'⟩ := ((Metric.tendsto_nhds.mp hc _ hl).and (hh.eventually (gt_mem_nhds hl))).exists
  rw [Real.dist_eq] at hj
  refine ⟨j,(hb j).congr (ae_of_all _ fun z => by simp [Gate.inside,trimmedPair,trim]),hj.le,?_⟩
  intro e he hv
  have hp := radius_pos j
  have ha := hi.norm.const_mul (M*radius j*(2*l))
  have hu : ∀ᵐ z ∂U.law, ‖U.trimmedFlux R n i j e z‖ ≤ (M*radius j*(2*l))*‖U.massFlux R n i z‖ := by
    refine ae_of_all _ fun z => ?_
    rw [trimmedFlux,norm_mul,norm_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (Gate.spill_bound hm ..) (hv z)
      (norm_nonneg _) (by positivity)) (norm_nonneg _)
  refine ⟨ha.mono' ((Gate.spill_meas ..).mul (he.continuous.measurable.mul
    (U.massFlux_meas R n i))).aestronglyMeasurable hu,?_⟩
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le ha hu).trans ((integral_const_mul _ _).le.trans hj'.le)
end Quadratic.Construction
end
end LSV.Calibration.CIR
