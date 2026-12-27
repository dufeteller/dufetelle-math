/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.SmoothDeviation

/-!
# Second derivatives and the factor generator of every cutoff
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace SmoothCut
variable {ν r y x : ℝ}

open Flux (radius radius_pos radius_le radius_limit)


variable (n : ℕ)

theorem θ_deriv_smooth (ν : ℝ) (hy : 0 ≤ y) : ContDiffAt ℝ ∞ (deriv (θ ν n)) y :=
  (θ_smooth n ν hy).derivWithin (by simp)

theorem θ_second (ν : ℝ) : ∃ K : ℝ, ∀ y > 0, |deriv (deriv (θ ν n)) y| ≤ K := by
  by_cases hn : n = 0
  · subst n
    refine ⟨2,fun y hy => ?_⟩
    have hh : deriv (θ ν 0) =ᶠ[𝓝 y] fun x => 1/(1+x)^2 :=
      (lt_mem_nhds hy).mono fun _ hz => θ_initial ν (le_of_lt hz)
    have hd := (hasDerivAt_const y (1:ℝ)).div (((hasDerivAt_id' y).const_add 1).pow 2)
      (by change (1+y)^2 ≠ 0; positivity)
    have he : deriv (deriv (θ ν 0)) y = -2/(1+y)^3 := by
      rw [hh.deriv_eq,show deriv (fun x => 1/(1+x)^2) y = _ from hd.deriv]
      norm_num
      field_simp
    rw [he,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_of_pos (by positivity)]
    exact div_le_self (by norm_num) (one_le_pow₀ (by linarith))
  have hr := radius_pos n
  have hc := pos ν
  refine ⟨C ν /radius n/radius n,fun y hy => ?_⟩
  have hd := ((((contDiff_infty_iff_deriv.mp (smooth ν)).2.differentiable (by simp)
    (y/radius n)).hasDerivAt.comp y ((hasDerivAt_id' y).div_const (radius n))).div_const (radius n))
  have he : deriv (θ ν n) = fun v => deriv (shape ν) (v/radius n)/radius n :=
    funext (θ_derivative n ν hn)
  have hh : |deriv (deriv (shape ν)) (y/radius n)| ≤ C ν := by
    rcases le_or_gt (y/radius n) 2 with h|h
    · exact ((envelope ν).choose_spec.2 _ ⟨by positivity,h⟩).2.2
    rw [(far_deriv _ h).2,abs_zero]
    exact hc.le
  rw [he,show deriv (fun v => deriv (shape ν) (v/radius n)/radius n) y = _ from hd.deriv,
    ← mul_div_assoc, mul_one,abs_div,abs_div,abs_of_pos hr]
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hr.le) hr.le

variable (P : Parameters)

def reaction (y : ℝ) := P.generator y (deriv (θ P.ν n) y) (deriv (deriv (θ P.ν n)) y)

theorem reaction_meas : Measurable (reaction n P) := by
  unfold reaction Parameters.generator Parameters.drift
  have hm := measurable_deriv (θ P.ν n)
  have hh := measurable_deriv (deriv (θ P.ν n))
  fun_prop

theorem reaction_eq (y : ℝ) :
    reaction n P y = P.σ^2/2*(P.ν*deriv (θ P.ν n) y + y*deriv (deriv (θ P.ν n)) y)
      - P.κ*(y*deriv (θ P.ν n) y) := by
  unfold reaction Parameters.generator Parameters.drift
  linear_combination -deriv (θ P.ν n) y * P.index

end SmoothCut
end
end LSV.Calibration.CIR
