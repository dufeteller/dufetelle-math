/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Ramp

/-!
# Selecting separated tail cutoffs from only the initial first moment
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace Plain
variable {r y : ℝ}

structure Scales where
  R : ℕ → ℝ
  start : 1 ≤ R 0
  gap : ∀ n, 2*R n < R (n+1)

namespace Scales
variable (S : Scales)

theorem large (n : ℕ) : (2:ℝ)^n ≤ S.R n := by
  induction n with
  | zero => simpa using S.start
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih two_pos.le).trans (S.gap _).le

theorem pos (n : ℕ) : 0 < S.R n := lt_of_lt_of_le (by positivity) (S.large n)

theorem strict : StrictMono S.R :=
  strictMono_nat_of_lt_succ fun n => by linarith [S.pos n,S.gap n]

theorem tends : Tendsto S.R atTop atTop :=
  tendsto_atTop_mono S.large (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem separated {i j : ℕ} (h : i < j) : 2*S.R i < S.R j :=
  (S.gap i).trans_le (S.strict.monotone h)

theorem select (u : ℕ → ℝ) : ∃ S : Scales, ∀ n, u n ≤ S.R n := by
  let R (n : ℕ) := Nat.rec (motive := fun _ => ℝ) (max 1 (u 0)) (fun k a => max (2*a+1) (u (k+1))) n
  have hg (n : ℕ) : 2*R n < R (n+1) :=
    (lt_add_one _).trans_le (le_max_left _ _)
  refine ⟨⟨R,le_max_left _ _,hg⟩,fun n => ?_⟩
  cases n <;> exact le_max_right _ _

end Scales

variable {μ : ProbabilityMeasure (ℝ × ℝ)}
  (hy : ∀ᵐ w ∂(μ : Measure (ℝ × ℝ)), 0 ≤ w.2)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))

include hy hi

theorem choose_scales :
    ∃ S : Scales, ∀ n, (∫ w, ramp (S.R n) w.2 ∂(μ : Measure (ℝ × ℝ))) ≤ (1/2:ℝ)^(n+1) := by
  have ht : Tendsto (fun r => ∫ w, ramp r w.2 ∂(μ : Measure (ℝ × ℝ))) atTop (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence (μ := (μ : Measure (ℝ × ℝ)))
      (F := fun r w => ramp r w.2) (f := fun _ => (0:ℝ)) (l := atTop) Prod.snd
      (.of_forall fun r => ((ramp_continuous r).comp continuous_snd).aestronglyMeasurable)
      (.of_forall fun r => hy.mono fun w hw => by
        rw [Real.norm_of_nonneg (ramp_nonneg r hw)]
        exact ramp_upper _ hw) hi
      (ae_of_all _ fun w => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop w.2] with r hr h
        exact (ramp_zero hr h).symm))
    simpa using hh
  choose u hu using fun n : ℕ => eventually_atTop.1
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < (1/2:ℝ)^(n+1) by positivity)))
  obtain ⟨S,hS⟩ := Scales.select u
  exact ⟨S,fun n => le_of_lt (hu n _ (hS n))⟩

end Plain

end
end LSV.Calibration.CIR
