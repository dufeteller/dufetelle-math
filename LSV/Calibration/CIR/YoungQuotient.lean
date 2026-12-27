/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungCompare

/-!
# Weak convergence for bounded quotients with a singularity at zero mean
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)

variable {g : Sample → ℝ} {w : ℝ × ℝ → ℝ}


def δ (n : ℕ) := 1 / ((n:ℝ)+1)
theorem δ_pos (n : ℕ) : 0 < δ n := by unfold δ; positivity

theorem denom_pos (n : ℕ) (a : Sample) : 0 < a.mean + δ n :=
  add_pos_of_nonneg_of_pos a.nonnegative (δ_pos n)

def regular (f : BoundedContinuousFunction Sample ℝ) (n : ℕ) :
    BoundedContinuousFunction Sample ℝ :=
  .ofNormedAddCommGroup (fun a => f a/(a.mean + δ n))
    (f.continuous.div (Sample.mean_continuous.add continuous_const)
      (fun a => (denom_pos n a).ne')) (‖f‖/δ n) (by
        intro a
        rw [norm_div,Real.norm_of_nonneg (denom_pos n a).le]
        exact div_le_div₀ (norm_nonneg _) (f.norm_coe_le_norm a) (δ_pos n)
          (le_add_of_nonneg_left a.nonnegative))

def error (C : ℝ) (n : ℕ) :=
  regular (BoundedContinuousFunction.const Sample (C * δ n)) n

theorem quotient (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))
    (hm : Measurable g) (hb : ∀ a, ‖g a‖ ≤ C)
    (f : BoundedContinuousFunction Sample ℝ)
    (he : ∀ a : Sample, Rigidity.Admissible a.state → f a = a.mean*g a) :
    L.Weak g := by
  refine L.dominated hi hm hb (regular f) (error C) ?_ ?_ ?_
  · intro n a ha
    change ‖g a-f a/(a.mean + δ n)‖ ≤ C*δ n/(a.mean + δ n)
    have hh := denom_pos n a
    rw [he a ha,show g a - a.mean*g a/(a.mean + δ n) =
      g a*δ n/(a.mean + δ n) by field_simp; ring,
      norm_div,norm_mul,Real.norm_of_nonneg (δ_pos n).le,Real.norm_of_nonneg hh.le]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hb a) (δ_pos n).le) hh.le
  · intro n a
    have hc := (norm_nonneg _).trans (hb a)
    change ‖C*δ n/(a.mean + δ n)‖ ≤ C
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg hc (δ_pos n).le)
      (denom_pos n a).le),div_le_iff₀ (denom_pos n a)]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left a.nonnegative) hc
  intro a ha
  have hh : 0 < a.mean := ha.bias.positive
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl := (ht.const_mul C).div (ht.const_add a.mean) (by simpa using hh.ne')
  simp only [mul_zero,add_zero,zero_div] at hl
  exact hl

end Young

end FirstMoment

end
end LSV.Calibration.CIR
