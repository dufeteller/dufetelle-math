/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CriticalScale

/-!
# Endpoint loss at the critical conditional exponent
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


def massConstant (P : Parameters) (C : ℝ) := 4*(1+bonus P.ν)*C

theorem Critical.residual_bound (h : L.Critical C z) (hn : 0 < n) :
    |L.residual (radius n) z| ≤ massConstant P C * step n^2 := by
  obtain _|n := n
  · omega
  have hb := bonus_pos P.positive
  have he : L.residual (radius (n+1)) z = ∫ y, L.conditional (z,y) -
      chi P.ν (radius (n+1)) y * L.conditional (z,y) ∂ray := by
    rw [integral_sub h.density (h.toFibre.retention _).1,h.mass,residual]
  rw [he]
  refine (abs_integral_le_integral_abs ..).trans ?_
  have hi := (h.density.sub (h.toFibre.retention (radius (n+1))).1).abs
  have hj := (h.density.indicator (measurableSet_Iio (a := radius n))).const_mul (1+bonus P.ν)
  refine (integral_mono hi hj ?_).trans ?_
  · intro y
    simp only [Pi.sub_apply,← one_sub_mul,abs_mul,abs_of_nonneg (h.nonnegative y)]
    by_cases hy : y ∈ Iio (radius n)
    · rw [indicator_of_mem hy]
      refine mul_le_mul_of_nonneg_right ?_ (h.nonnegative y)
      obtain ⟨hl,hu⟩ := chi_bounds P.positive (radius (n+1)) y
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    rw [indicator_of_notMem hy]
    have hh : radius n ≤ y := le_of_not_gt hy
    have := radius_pos n
    simp [chi,radius_succ,not_le.mpr (by linarith : radius n / 8 < y),
      not_le.mpr (by linarith : 2*(radius n/8) < y)]
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.bound n) (by positivity : 0 ≤ 1+bonus P.ν)).trans_eq ?_
  rw [step_succ,massConstant]
  ring

theorem Critical.loss (h : L.Critical C z) (hn : 0 < n) :
    L.lossDensity (radius n) z ≤ F.q.q z * (massConstant P C * step n^2)^2 :=
  (h.toFibre.loss_bounds _).2.trans (mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr ((h.residual_bound hn).trans (le_abs_self _))) h.positive.le)

theorem half_retained (P : Parameters) (C : ℝ) :
    ∀ᶠ n in atTop, massConstant P C * step n^2 ≤ 1/2 := by
  have ht := (step_limit.pow 2).const_mul (massConstant P C)
  norm_num at ht
  exact ht.eventually (ge_mem_nhds (by norm_num))
end Limit

end Sequence

end
end LSV.Calibration.CIR
