/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.DynamicDensity
import LSV.Calibration.CIR.SmoothDeviation

/-!
# Centered horizontal derivatives for the mass equation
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


def unitWeight : Multiplier := ⟨fun _ => 1,1,measurable_const,one_pos,fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
def testWeight (P : Parameters) (n : ℕ) : Multiplier :=
  ⟨θ P.ν n,C P.ν,SmoothCut.meas _ _,SmoothCut.pos _,fun _ hy => (SmoothCut.level_bounds P.positive n hy).1⟩

abbrev Z := U.S (testWeight P n)
def turn (z : ℝ × ℝ) := U.dS (testWeight P n) z - U.dS unitWeight z
def centered (s : Cylinder) := (θ P.ν n s.2-1)*(2*U.root s*U.slope s)

theorem turn_meas : Measurable (U.turn n) := (U.dS_meas _).sub (U.dS_meas _)

theorem unit_mass (hz : U.h.Fibre z) : U.S unitWeight z = 1 := by
  simpa only [S,density,unitWeight,one_mul] using! hz.biased.2

theorem centered_integral (hz : U.h.Fibre z) (hi : Integrable (fun y => U.charge (z,y)) ray) :
    Integrable (fun y => U.centered n (z,y)) ray ∧
    (∫ y, U.centered n (z,y) ∂ray) = U.turn n z := by
  have ha := (U.differential_row (testWeight P n) hz hi).1
  have hb := (U.differential_row unitWeight hz hi).1
  have he : (fun y => U.centered n (z,y)) = (fun y => U.differential (testWeight P n) (z,y) -
      U.differential unitWeight (z,y)) := by
    funext y
    dsimp only [centered,differential,testWeight,unitWeight]
    ring
  rw [he,integral_sub ha hb]
  exact ⟨ha.sub hb,rfl⟩

theorem Z_derivative : ∀ᵐ t ∂Fisher.times D.T,
    SectionDerivative univ (fun x => U.Z n (t,x)) (fun x => U.turn n (t,x)) := by
  have hh := U.h.fibres
  rw [Sequence.base_plane] at hh
  filter_upwards [U.section_derivative (testWeight P n),U.section_derivative unitWeight,
    Measure.ae_ae_of_ae_prod hh] with t ht hu he
  have hc : SectionDerivative univ (fun _ => -1) (fun _ => 0) :=
    .smooth_line contDiff_const fun _ => hasDerivAt_const _ _
  refine ((ht.sub hu).sub hc).replace ?_ (ae_of_all _ fun _ => by simp only [turn,sub_zero])
  filter_upwards [he] with x hx
  rw [U.unit_mass hx]
  ring

theorem Z_bounds (hz : U.h.Fibre z) : U.Z n z ∈ Icc 0 (C P.ν) := by
  refine ⟨integral_nonneg_of_ae ?_,(le_abs_self _).trans
    (abs_integral_le_integral_abs.trans (U.density_row (testWeight P n) hz).2)⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact mul_nonneg (SmoothCut.level_bounds P.positive n hy).1.1 (sq_nonneg _)

theorem Z_error (hz : U.h.Fibre z) :
    |U.Z n z - 1| ≤ C P.ν*U.biasedNear n z := by
  have hh := hz.biased.1.indicator (SmoothCut.window_meas n)
  have hc := (U.density_row (testWeight P n) hz).1
  rw [← hz.biased.2,biasedNear,Z,S,← integral_sub hc hz.biased.1,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (hc.sub hz.biased.1).abs
    (hh.const_mul _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  dsimp only [Pi.abs_apply,Pi.sub_apply,density,testWeight]
  by_cases h : y ∈ window n
  · rw [indicator_of_mem h,← sub_one_mul,abs_mul,abs_of_nonneg (sq_nonneg (U.root (z,y)))]
    exact mul_le_mul_of_nonneg_right (SmoothCut.deviation n P.positive hy) (sq_nonneg _)
  rw [indicator_of_notMem h,SmoothCut.outside _ _ h,one_mul,sub_self,abs_zero,mul_zero]

end Quadratic.Construction
end
end LSV.Calibration.CIR
