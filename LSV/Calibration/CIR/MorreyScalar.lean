/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.MorreyInterior
import LSV.Calibration.V5.ScalarBands

/-!
# Passing the spatial modulus from the rescaled flow to the price density
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic
namespace Morrey
variable {U : Flow} {a b c d t x y h r s M K : ℝ}

open V5 (averageLaw SliceLaw Elliptic PriceEquation density bump_support bump_compact mesh mesh_pos mesh_limit)
variable {f q : Field} {T δ B : ℝ} {Q : ℝ → ProbabilityMeasure ℝ} {z : Pt}


theorem density_limit {q : ℝ → ℝ} (hl : SliceLaw (Q t) q) (hc : Continuous q) (x : ℝ) :
    Tendsto (fun n => density Q (mesh n) (t,x)) atTop (𝓝 (q x)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨r,hr,hu⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := x)) (ε/2) (half_pos he)
  filter_upwards [mesh_limit.eventually (gt_mem_nhds hr)] with n hn
  let k := scalarScaledBump (mesh n)
  have hk : Continuous k := (scalarScaledBump_smooth _).continuous
  have hs : HasCompactSupport k := bump_compact (mesh_pos n)
  have hi : Integrable (fun y => k (x-y)) :=
    (hk.integrable_of_hasCompactSupport hs).comp_sub_left x
  have hm : (∫ y, k (x-y)) = 1 :=
    (integral_sub_left_eq_self k volume x).trans (scalarScaledBump_mass _ (mesh_pos n))
  have hj : Integrable (fun y => q y*k (x-y)) := by
    have hu : Continuous (fun y => k (x-y)) := hk.comp (continuous_const.sub continuous_id)
    exact (hc.mul hu).integrable_of_hasCompactSupport ((hs.comp_homeomorph
      (Homeomorph.subLeft x)).mul_left)
  have hg : density Q (mesh n) (t,x) = ∫ y, q y*k (x-y) := by
    simp only [density,averageLaw,scalarMeasureConvolution,mul_one,hl.integral,k]
  have hh : (∫ y, k (x-y)*q x) = q x := by rw [integral_mul_const,hm,one_mul]
  change dist (density Q (mesh n) (t,x)) (q x) < ε
  rw [dist_eq_norm,hg,← hh,← integral_sub hj (hi.mul_const _)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.mul_const (ε/2)) ?_) ?_
  · filter_upwards with y
    rw [mul_comm (q y),← mul_sub,norm_mul,Real.norm_of_nonneg
      (scalarScaledBump_nonnegative _ (mesh_pos n) _)]
    by_cases hz : k (x-y) = 0
    · simp [k] at hz
      simp [k,hz]
    have hs : |x-y| ≤ mesh n := abs_le.mpr
      (bump_support (mesh_pos n) (subset_tsupport _ hz))
    have hl := hu (show dist y x < r by rw [dist_comm,Real.dist_eq]; exact hs.trans_lt hn)
    rw [dist_eq_norm] at hl
    exact mul_le_mul_of_nonneg_left hl.le (scalarScaledBump_nonnegative _ (mesh_pos n) _)
  rw [integral_mul_const,hm,one_mul]
  exact half_lt_self he

theorem height_difference (Q : ℝ → ProbabilityMeasure ℝ)
    (hδ : 0 < δ) (hg : U.g = (fun w => r*V5.slope Q δ (zoom z r w))) (x y : ℝ) :
    density Q δ (z.1,z.2+r*x) - density Q δ (z.1,z.2+r*y) = U.u (0,x) - U.u (0,y) := by
  let F (x : ℝ) := density Q δ (z.1,z.2+r*x)
  have hd (x) : HasDerivAt F (U.g (0,x)) x := by
    rw [hg]
    simp only [zoom,mul_zero,add_zero]
    have he := V5.average_dx Q (scalarScaledBump_smooth _) (bump_compact hδ)
      (Bdd.const 1) z.1 (z.2+r*x)
    simpa only [mul_one,mul_comm] using! he.comp x (((hasDerivAt_id' x).const_mul r).const_add z.2)
  have hc : Continuous (fun x => U.g (0,x)) := U.cg.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable y x)).symm.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => U.dx 0 x) (hc.intervalIntegrable y x))

end Morrey

end
end LSV.Calibration.CIR
