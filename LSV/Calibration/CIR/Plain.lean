/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.PlainGrowth
import LSV.Calibration.CIR.TailCost

/-!
# Full smooth first-moment potential in (4.3)
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open scoped ContDiff
namespace Plain.Scales
variable (S : Scales) {y : ℝ}

theorem smooth : ContDiff ℝ ∞ S.U := by
  rw [contDiff_infty_iff_deriv,show deriv S.U = S.first from funext fun y => (S.derivative y).deriv]
  refine ⟨fun y => (S.derivative y).differentiableAt,contDiff_iff_contDiffAt.mpr fun y => ?_⟩
  obtain ⟨N,hN⟩ := (S.tends.eventually (eventually_gt_atTop y)).exists
  change y < S.R N at hN
  have hc : ContDiff ℝ ∞ (fun z => 1 + ∑ n ∈ Finset.range N, step (S.R n) z) :=
    contDiff_const.add (ContDiff.sum fun _ _ => step_smooth _)
  apply hc.contDiffAt.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hN] with z hz
  exact congrArg (1 + ·) (S.truncate (fun _ hr _ hu => step_zero hr hu.le) hz)

theorem slope_log (hy : 0 ≤ y) : S.first y ≤ 2 + log (1+y) / log 2 := by
  let a := log (1+y) / log 2
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have ha : 0 ≤ a := div_nonneg (log_nonneg (by linarith)) hl.le
  let N := ⌊a⌋₊+1
  have he : a < (N:ℝ) := by simpa [N] using Nat.lt_floor_add_one a
  have hh : log (1+y) < log ((2:ℝ)^N) := by
    rw [log_pow]
    exact (div_lt_iff₀ hl).mp he
  have hg := (log_lt_log_iff (by positivity) (by positivity)).mp hh
  refine (S.slope_upper (N := N) (by linarith)).trans ?_
  change 1+(↑(⌊a⌋₊+1) : ℝ) ≤ 2+a
  rw [Nat.cast_add,Nat.cast_one]
  linarith [Nat.floor_le ha]

end Plain.Scales

/-- All the choices of (4.3) are made from the initial law alone.
The same potential works for every strictly positive CIR parameter triple. -/
theorem plain_potential {μ : ProbabilityMeasure (ℝ × ℝ)}
    (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    ∃ S : Plain.Scales, S.potential.Initial μ ∧
      (∫ w, S.U w.2 ∂(μ : Measure (ℝ × ℝ))) ≤ 2 + ∫ w, w.2 ∂(μ : Measure (ℝ × ℝ)) ∧
      ContDiff ℝ ∞ S.U ∧ Tendsto (fun y => S.U y/y) atTop atTop ∧
      (∀ y ≥ 0, S.first y ∈ Icc 1 (2+log (1+y)/log 2)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y ≥ 0, ‖y*S.second y‖ ≤ C) ∧
      ∀ P : Parameters, ∃ C : ℝ, ∀ y ≥ 0,
        P.generator y (S.first y) (S.second y) ≤ C := by
  obtain ⟨S,hS⟩ := Plain.choose_scales hy hi
  obtain ⟨h₁,h₂⟩ := S.initial hy hi hS
  exact ⟨S,h₁,h₂,S.smooth,S.superlinear,fun y h => ⟨S.slope_lower y,S.slope_log h⟩,
    S.curvature_bound,S.drift_bound⟩

end
end LSV.Calibration.CIR
