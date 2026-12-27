/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CrossingTotal

/-!
# The moving mass and the second telescoping sum (66)–(67)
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


/-- The zero term is inserted so that all increments have the same formula. -/
def moving (n : ℕ) : ℕ → Field
  | 0 => fun _ => 0
  | i+1 => fun z => U.layer (n+i+1) z * (U.kept R n (i+1)).value z

def increment (z : ℝ × ℝ) := U.moving R n (i+1) z - U.moving R n i z

theorem moving_meas : Measurable (U.moving R n i) := by
  cases i with
  | zero => exact measurable_const
  | succ i => exact (U.layer_meas _).mul (U.kept R n (i+1)).measurable

def movingCap (P : Parameters) := SmoothCut.C P.ν * stepLimit P

theorem moving_bound (hz : U.Values z) : |U.moving R n i z| ≤ movingCap P := by
  cases i with
  | zero =>
    rw [moving,abs_zero]
    exact (mul_pos (SmoothCut.pos _) (stepLimit_pos _)).le
  | succ i =>
    have hl := (U.layer_bounds (n+i+1) hz).1
    rw [moving,abs_mul,abs_of_pos hl.1]
    exact mul_le_mul hl.2 (U.kept_le R n (i+1) hz) (abs_nonneg _) (SmoothCut.pos _).le

theorem moving_limit (hz : U.Values z) :
    Tendsto (fun i => U.moving R n i z) atTop (𝓝 (U.retained R n z)) := by
  obtain ⟨Q,_,_,he,_⟩ := hz.profile
  have ht := (SmoothCut.L_limit Q).congr (fun j => he j)
  have hh : Tendsto (fun i : ℕ => n+i+1) atTop atTop :=
    tendsto_atTop_mono (fun i => by simp only [id_eq]; omega) tendsto_id
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ha := (ht.comp hh).mul ((tendsto_add_atTop_iff_nat 1).mpr (U.kept_limit R n hz))
  rw [one_mul] at ha
  exact ha

theorem estimate_sixty_seven :
    Tendsto (fun l => ∫ z, ((∑ i ∈ Finset.range l, U.increment R n i z) -
      U.retained R n z)^2 ∂U.law) atTop (𝓝 0) := by
  have hm := aestronglyMeasurable_of_tendsto_ae (μ := U.law) atTop
    (fun i => (U.moving_meas R n i).aestronglyMeasurable)
    (U.paid_values.mono fun z hz => U.moving_limit R n hz)
  have he (l : ℕ) (z : ℝ × ℝ) : ∑ i ∈ Finset.range l, U.increment R n i z =
      U.moving R n l z := by
    simp only [increment,Finset.sum_range_sub (fun i => U.moving R n i z)]
    rw [show U.moving R n 0 z = 0 from rfl,sub_zero]
  simp only [he]
  rw [← MeasureTheory.integral_zero (ℝ × ℝ) ℝ (μ := U.law)]
  refine tendsto_integral_of_dominated_convergence _
    (fun i => (((U.moving_meas R n i).aestronglyMeasurable.sub hm).pow 2))
    (U.one_budget.integrable.const_mul ((movingCap P + movingCap P)^2)) (fun i => ?_) ?_
  · filter_upwards [U.paid_values] with z hz
    have hl := le_of_tendsto (U.moving_limit R n hz).abs
      (Eventually.of_forall fun j => U.moving_bound R n j hz)
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs,mul_one]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (U.moving_bound R n i hz) hl)) 2
  filter_upwards [U.paid_values] with z hz
  simpa using ((U.moving_limit R n hz).sub_const (U.retained R n z)).pow 2
end Quadratic.Construction
end
end LSV.Calibration.CIR
