/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Action
import LSV.Calibration.CIR.Deviation
import LSV.Calibration.V5.Supply

/-!
# Cancellation of the conditional size bias in the dual generator
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

variable (D : Market) (m : ℕ)

def supply (z : A.Site D) (y : ℝ) :=
  (∑ i, z.2.1 i * A.action D m (A.test i) z y) -
    D.a (z.1,z.2.2)*y/A.M (A.point D m z)/2 *
      A.difference (D.temp m z.1) z.2.1 z.2.2

def net (z : A.Site D) :=
  ∫ y, (A.slice (A.point D m z)).u y * A.supply D m z y ∂ray

theorem net_eq (z : A.Site D) :
    let w := A.point D m z
    Integrable (fun y => (A.slice w).u y * A.supply D m z y) ray ∧
    A.net D m z = (∑ i, z.2.1 i * A.generator D m (A.test i) z) -
      D.a (z.1,z.2.2)/2 * A.difference (D.temp m z.1) z.2.1 z.2.2 := by
  intro w
  let a := D.a (z.1,z.2.2)
  let c := A.difference (D.temp m z.1) z.2.1 z.2.2
  let F (i : ι) (y : ℝ) := z.2.1 i * ((A.slice w).u y * A.action D m (A.test i) z y)
  have hi (i : ι) : Integrable (F i) ray :=
    (A.generator_eq D m (A.test i) z).1.const_mul _
  have he : (fun y => (A.slice w).u y * A.supply D m z y) =
      fun y => (∑ i, F i y) - a/2*c/A.M w * ((A.slice w).u y*y) := by
    funext y
    unfold supply F a c w
    rw [mul_sub,Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    ring
  change _ ∧ (∫ y, (A.slice w).u y * A.supply D m z y ∂ray) = _
  rw [he]
  have hs := integrable_finsetSum (s := Finset.univ) (fun i _ => hi i)
  have hj := (A.M_integrable w).const_mul (a/2*c/A.M w)
  refine ⟨hs.sub hj,?_⟩
  rw [integral_sub hs hj,integral_finsetSum _ (fun i _ => hi i),integral_const_mul,
    show (∫ y, (A.slice w).u y*y ∂ray) = A.M w from rfl,div_mul_cancel₀ _ (A.M_pos w).ne']
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [(A.generator_eq D m (A.test i) z).2,← integral_const_mul]

variable (Q : ProbabilityMeasure ℝ) (s : D.Time) (v : ι → ℝ)

theorem scalar_integrable :
    Integrable (fun x => D.a (s,x)/2*A.difference (D.temp m s) v x) (Q : Measure ℝ) := by
  have hc : Continuous (A.difference (D.temp m s) v) :=
    (A.continuous_slopeXX.sub A.continuous_slopeX).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have hk : HasCompactSupport (A.difference (D.temp m s) v) :=
    HasCompactSupport.intro A.support_compact (fun _ hx => A.difference_outside _ _ hx)
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hc
  refine Integrable.of_bound ((((D.H.measurable.comp
    (measurable_const.prodMk measurable_id)).div_const (2:ℝ)).mul
      hc.measurable).aestronglyMeasurable) (D.H.hi/2*B) (ae_of_all _ fun x => ?_)
  rw [norm_mul,norm_div,Real.norm_eq_abs,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul (div_le_div_of_nonneg_right
    ((D.target A.P).abs_le _ (Ioc_subset_Icc_self s.2) x) (by norm_num))
      (hB x) (norm_nonneg _) (half_pos (D.target A.P).amax_pos).le

theorem average_net :
    Integrable (fun x => A.net D m (s,v,x)) (Q : Measure ℝ) ∧
    (∫ x, A.net D m (s,v,x) ∂(Q : Measure ℝ)) =
      (∑ i, v i * ∫ x, A.generator D m (A.test i) (s,v,x) ∂(Q : Measure ℝ)) -
      ∫ x, D.a (s,x)/2*A.difference (D.temp m s) v x ∂(Q : Measure ℝ) := by
  have hi (i : ι) := ((A.generator_regular D m (A.test i)).integrable s v (Q : Measure ℝ)).const_mul (v i)
  have hk := A.scalar_integrable D m Q s v
  have hs := integrable_finsetSum (s := Finset.univ) (fun i _ => hi i)
  simp_rw [fun z => (A.net_eq D m z).2]
  refine ⟨hs.sub hk,?_⟩
  rw [integral_sub hs hk,integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_const_mul]

end Stage

end
end LSV.Calibration.CIR
