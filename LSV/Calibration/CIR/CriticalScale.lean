/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MassCompensation

/-!
# Geometric radii for the critical exponent in (8.5)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

open LSV.Interval (Cylinder Model)

open LSV.Interval (Strong point measurable_point)

namespace Limit
variable {F} (L : F.Limit)

variable {i : Axis} {m : Mode} {G : Cylinder → ℝ} {r R : ℝ}

open Physical
variable {z : ℝ × ℝ}

variable {L} {S : Strip D} {a : ℝ → ℝ} {t x u : ℝ}

variable {c : Convention D} {K : ℝ≥0} {W : ℝ × ℝ → ℝ} {B : ℝ}

variable {C : ℝ} {n : ℕ}


def step (n : ℕ) : ℝ := (1/2 : ℝ)^n
def radius (n : ℕ) : ℝ := step n ^ 3

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_le (n : ℕ) : step n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem step_succ (n : ℕ) : step (n+1) = step n / 2 := by
  rw [step,step,pow_succ]; ring

theorem step_limit : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem radius_pos (n : ℕ) : 0 < radius n := pow_pos (step_pos n) _

theorem radius_le (n : ℕ) : radius n ≤ 1 :=
  pow_le_one₀ (step_pos n).le (step_le n)

theorem radius_succ (n : ℕ) : radius (n+1) = radius n / 8 := by
  rw [radius,radius,step_succ]; ring

theorem radius_power (n : ℕ) {b : ℝ} (hb : 2/3 ≤ b) :
    radius n ^ b ≤ step n ^ 2 := by
  refine (rpow_le_rpow_of_exponent_ge (radius_pos n) (radius_le n) hb).trans_eq ?_
  rw [radius,← rpow_natCast_mul (step_pos n).le]
  norm_num [rpow_two]

def smallMass (L : F.Limit) (z : ℝ × ℝ) (s : ℝ) :=
  ∫ y, (Iio s).indicator (fun v => L.conditional (z,v)) y ∂ray

/-- Power control of the conditional probability of (0,s) on one strip. -/
def ConditionalDecay (L : F.Limit) (S : Strip D) : Prop :=
  ∃ (C b : ℝ), 0 ≤ C ∧ 2/3 ≤ b ∧
    ∀ᵐ z ∂S.area, ∀ s ∈ Ioo (0:ℝ) 1, L.smallMass z s ≤ C*s^b

structure Critical (L : F.Limit) (C : ℝ) (z : ℝ × ℝ) : Prop extends L.Fibre z where
  large : 1 ≤ C
  bound : ∀ n : ℕ, L.smallMass z (radius n) ≤ C*step n^2

theorem ConditionalDecay.critical (h : L.ConditionalDecay S) :
    ∃ C ≥ 1, ∀ᵐ z ∂S.area, L.Critical C z := by
  obtain ⟨C,b,hc,hb,hh⟩ := h
  refine ⟨C+1,by linarith,?_⟩
  filter_upwards [hh,ae_mono (S.le_base P) L.fibres] with z hz hf
  refine ⟨hf,by linarith,?_⟩
  rintro (_|n)
  · have hl : L.smallMass z (radius 0) ≤ 1 := by
      refine (integral_mono (hf.density.indicator measurableSet_Iio) hf.density ?_).trans_eq hf.mass
      intro y
      by_cases hy : y ∈ Iio (radius 0)
      · rw [indicator_of_mem hy]
      rw [indicator_of_notMem hy]; exact hf.nonnegative y
    simpa [step] using hl.trans (show 1 ≤ C+1 by linarith)
  have he : radius (n+1) < 1 := by rw [radius_succ]; linarith [radius_le n]
  exact (hz _ ⟨radius_pos _,he⟩).trans
    (mul_le_mul (by linarith) (radius_power _ hb) (by have := radius_pos (n+1); positivity)
      (by linarith))
end Limit

end Sequence

end
end LSV.Calibration.CIR
