/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Series

/-!
# Superlinearity, bounded rescaled curvature and the CIR drift bound in (4.3)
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

theorem superlinear : Tendsto (fun z => S.U z / z) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  obtain ⟨N,hN⟩ := exists_nat_gt (2*K)
  filter_upwards [eventually_ge_atTop (4*S.R N)] with z hz
  have hp : 0 < z := lt_of_lt_of_le (mul_pos (by norm_num) (S.pos N)) hz
  have hb : (N:ℝ)*(z/2) ≤ S.series ramp z := by
    have hh := S.summable (f := ramp) (fun _ hr _ hu => ramp_zero hr hu.le) z
    refine le_trans ?_ (hh.sum_le_tsum (Finset.range N) fun _ _ => ramp_nonneg _ hp.le)
    have hsum : (N:ℝ)*(z/2) = ∑ _i ∈ Finset.range N, z/2 := by simp
    rw [hsum]
    refine Finset.sum_le_sum fun i hi => ?_
    have he := S.strict.monotone (Finset.mem_range.mp hi).le
    exact (show z/2 ≤ z-2*S.R i by linarith).trans (ramp_lower (S.pos i) (by linarith))
  rw [le_div_iff₀ hp,U]
  linarith only [hb,mul_lt_mul_of_pos_right hN hp,hp]

theorem curvature_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ≥ 0, ‖z*S.second z‖ ≤ C := by
  obtain ⟨B,hB,h⟩ := curvature
  refine ⟨B,hB,fun z hz => ?_⟩
  by_cases he : ∃ i, z ∈ Icc (S.R i) (2*S.R i)
  · obtain ⟨i,hi⟩ := he
    have he' : S.second z = deriv (step (S.R i)) z := by
      unfold second series
      refine tsum_eq_single i (fun j hj => deriv_zero (S.pos j) ?_)
      rcases lt_or_gt_of_ne hj with hj|hj
      · exact Or.inr ((S.separated hj).trans_le hi.1)
      exact Or.inl (hi.2.trans_lt (S.separated hj))
    rw [he']
    exact h _ (S.pos i) _ hz
  have h₀ (i : ℕ) : deriv (step (S.R i)) z = 0 := by
    apply deriv_zero (S.pos i)
    by_contra! h'
    exact he ⟨i,h'⟩
  simp only [second,series,h₀,tsum_zero,mul_zero,norm_zero,hB]

theorem drift_bound (P : Parameters) :
    ∃ C : ℝ, ∀ z ≥ 0, P.generator z (S.first z) (S.second z) ≤ C := by
  obtain ⟨B,hB,h⟩ := S.curvature_bound
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_gt_atTop P.θ)).exists
  have hk := P.hk
  have ht := P.ht
  refine ⟨P.κ*P.θ*(1+N) + P.σ^2/2*B,fun z hz => ?_⟩
  have he : P.drift z * S.first z ≤ P.κ*P.θ*(1+N) := by
    have hp := S.slope_lower z
    rw [Parameters.drift]
    rcases le_total z P.θ with he|he
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (sub_le_self _ hz) hk.le)
        (S.slope_upper (he.trans_lt hN)) (by linarith) (by positivity)
    exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le
      (sub_nonpos.mpr he)) (by linarith)).trans (by positivity)
  have he' : z*S.second z ≤ B := (le_abs_self _).trans (h z hz)
  unfold Parameters.generator
  linarith only [he,mul_le_mul_of_nonneg_left he' (sq_nonneg P.σ)]

end Plain.Scales

end
end LSV.Calibration.CIR
