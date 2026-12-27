/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TaylorSeries

/-!
# Matching physical and relative scales in the two kernel families
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic hiding kernel
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}

open scoped ContDiff
open V5 (weighted weighted_bdd weighted_dx average_bdd average_dx plain_continuous)
variable {k : ℝ → ℝ} {C L p : ℝ}

open Fisher (kernel kernel_smooth kernel_compact kernel_support kernel_mass kernel_integrable)

open LSV.Interval (PriceDensity SectionDerivative)
open Fisher (smoothed times plane Section convolution_integrable)
variable {D : V5.Data} (H : V5.Target D) (P : PriceDensity D.T Q) (hQ : PriceEquation D.a D.T Q)

open Flux (radius radius_pos radius_le radius_limit)
open V5 (scoreCost measurable_scoreCost)
variable {n j : ℕ} {τ : ℝ}

variable {J : Field} {A : ℝ≥0∞}


def relative (n : ℕ) := (1/8:ℝ) * radius n
def width (d τ : ℝ) (n : ℕ) := d*√τ*relative n
def amplitude (s : ℝ) := 2*(1/8:ℝ)^s/(1-ratio s)
def factor (s d : ℝ) := d/8/(1-ratio s)

theorem relative_range (n : ℕ) : relative n ∈ Ioc (0:ℝ) (1/8) :=
  ⟨mul_pos (by norm_num) (radius_pos n),mul_le_of_le_one_right (by norm_num) (radius_le n)⟩

theorem width_pos (hd : 0 < d) (hτ : 0 < τ) (n : ℕ) : 0 < width d τ n :=
  mul_pos (by positivity) (relative_range n).1

theorem width_limit (d τ : ℝ) : Tendsto (width d τ) atTop (𝓝 0) := by
  unfold width relative
  simpa only [mul_zero] using (radius_limit.const_mul (1/8:ℝ)).const_mul (d*√τ)

theorem width_next (d τ : ℝ) (n : ℕ) : width d τ (n+1) = width d τ n/2 := by
  unfold width relative radius
  rw [pow_succ]
  ring

def values (Q : ℝ → ProbabilityMeasure ℝ) (J : Field) (d τ : ℝ) (n : ℕ) :=
  smoothed Q J (width d τ n)

def slopes (Q : ℝ → ProbabilityMeasure ℝ) (J : Field) (d τ : ℝ) (n : ℕ) :=
  gradient Q J (width d τ n)

def scaledSlope (Q : ℝ → ProbabilityMeasure ℝ) (J : Field) (s d τ : ℝ) (n : ℕ) : Field :=
  fun z => factor s d*√τ*(slopes Q J d τ n z / radius n^(s-1))

theorem step_eq (hd : 0 < d) (hτ : 0 < τ) (n : ℕ) (s : ℝ)
    (hj : Integrable (fun y => J (t,y)) (Q t : Measure ℝ)) (x : ℝ) :
    averageLaw Q (stepTest (amplitude s) (width d τ n)) J (t,x) / 2 / relative n^s =
      stepField s (values Q J d τ) n (t,x) := by
  rw [step_apply (width_pos hd hτ n) hj]
  unfold stepField values relative amplitude
  rw [width_next,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/8) (radius_pos n).le]
  have h₀ := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/8) s
  field_simp

theorem slope_eq (Q : ℝ → ProbabilityMeasure ℝ) (J : Field) (d τ s : ℝ) (n : ℕ) (z : Pt) :
    averageLaw Q (slopeTest (amplitude s) (width d τ n)) J z / 2 / relative n^s =
      scaledSlope Q J s d τ n z := by
  rw [slope_apply]
  unfold scaledSlope slopes amplitude factor
  rw [Real.rpow_sub (radius_pos n),Real.rpow_one]
  have h₀ := Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/8) s
  have hw : width d τ n = d*√τ*((1/8)*radius n) := rfl
  rw [show relative n^s = (1/8:ℝ)^s*radius n^s from Real.mul_rpow
    (by norm_num : (0:ℝ) ≤ 1/8) (radius_pos n).le]
  generalize gradient Q J (width d τ n) z = u
  rw [hw]
  field_simp

end Morrey

end
end LSV.Calibration.CIR
