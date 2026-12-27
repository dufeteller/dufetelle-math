/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Stage

/-!
# Supporting hyperplanes of the conditional partition for arbitrary finite rank
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (boundedTest)
open scoped BoundedContinuousFunction

theorem Slice.tangent (R S : Slice) (hw : R.mode = S.mode)
    (ht : R.τ = S.τ) (hν : R.ν = S.ν)
    (hi : Integrable (fun y => R.u y * (S.F y - R.F y)) ray) :
    R.psi + (∫ y, R.u y * (S.F y - R.F y) ∂ray) ≤ S.psi := by
  have he : S.reward R.u = fun y => R.reward R.u y + R.u y * (S.F y-R.F y) := by
    funext y
    unfold Slice.reward Slice.weight
    rw [hw,ht,hν]
    ring
  have hc : S.Competitor R.u := ⟨R.competitor.nonnegative,R.integrable,R.probability,by
    rw [he]
    exact R.competitor.finite.add hi⟩
  have he' := hc.maximal
  rwa [Slice.value,he,integral_add R.competitor.finite hi,
    show (∫ y, R.reward R.u y ∂ray) = R.psi from R.attained] at he'

namespace Stage
variable {ι : Type} [Fintype ι] (A : Stage ι)

def mean (f : ℝ × ℝ →ᵇ ℝ) (w : Inputs ι) :=
  ∫ y, (A.slice w).u y * f (w.2.2,y) ∂ray

theorem mean_integrable (f : ℝ × ℝ →ᵇ ℝ) (w : Inputs ι) :
    Integrable (fun y => (A.slice w).u y * f (w.2.2,y)) ray :=
  (A.slice w).integrable.mul_bdd
    (f.continuous.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun _ => f.norm_coe_le_norm _)

theorem mean_bound (f : ℝ × ℝ →ᵇ ℝ) (w : Inputs ι) : ‖A.mean f w‖ ≤ ‖f‖ := by
  apply (norm_integral_le_integral_norm _).trans
  have hi := A.mean_integrable f w
  refine (integral_mono_ae hi.norm ((A.slice w).integrable.mul_const ‖f‖) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [norm_mul,Real.norm_of_nonneg ((A.slice w).u_pos hy).le]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) ((A.slice w).u_pos hy).le
  rw [integral_mul_const,Slice.probability,one_mul]

theorem mean_continuous (f : ℝ × ℝ →ᵇ ℝ) : Continuous (A.mean f) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  apply (A.variation w).mean (fun z y => f (z.2.2,y)) _ _ (B := ‖f‖)
  · intro z y hy
    exact (f.norm_coe_le_norm _).trans (le_mul_of_one_le_right (norm_nonneg _)
      (le_add_of_nonneg_right hy.le))
  · intro; fun_prop
  · intro y _; fun_prop

theorem tangent (t : Ioi (0:ℝ)) (v w : ι → ℝ) (x : ℝ) :
    (A.slice (t,v,x)).psi + (∑ i, (w i - v i) * A.mean (boundedTest (A.test i)) (t,v,x)) ≤
      (A.slice (t,w,x)).psi := by
  let R := A.slice (t,v,x)
  let S := A.slice (t,w,x)
  let G (i : ι) (y : ℝ) := (w i - v i) * (R.u y * boundedTest (A.test i) (x,y))
  have hi (i : ι) : Integrable (G i) ray :=
    (A.mean_integrable (boundedTest (A.test i)) (t,v,x)).const_mul _
  have he : (fun y => R.u y * (S.F y - R.F y)) = fun y => ∑ i, G i y := by
    funext y
    change R.u y * ((A.z w x y - A.U.U y) - (A.z v x y - A.U.U y)) = _
    rw [sub_sub_sub_cancel_right,z,z,← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (w i-v i) * (R.u y * A.test i (x,y))
    ring
  have hg := R.tangent S rfl rfl rfl (by rw [he]; exact integrable_finsetSum _ fun i _ => hi i)
  rw [he,integral_finsetSum _ fun i _ => hi i] at hg
  simp only [G,integral_const_mul] at hg
  exact hg

theorem psi_bound (t : Ioi (0:ℝ)) (v : ι → ℝ) (x : ℝ) :
    |(A.slice (t,v,x)).psi| ≤ |(A.slice (t,0,0)).psi| + A.cap v := by
  have he : A.slice (t,0,x) = A.slice (t,0,0) := by
    simp [slice,z]
  have h₁ := A.tangent t 0 v x
  have h₂ := A.tangent t v 0 x
  rw [he] at h₁ h₂
  have hb (w : ι → ℝ) :
      |∑ i, v i * A.mean (boundedTest (A.test i)) (t,w,x)| ≤ A.cap v := by
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (A.mean_bound ..) (abs_nonneg _)
  simp only [Pi.zero_apply,zero_sub,sub_zero,neg_mul,Finset.sum_neg_distrib] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp (hb 0)).1,(abs_le.mp (hb v)).2,
    le_abs_self (A.slice (t,0,0)).psi,neg_le_abs (A.slice (t,0,0)).psi]

end Stage

end
end LSV.Calibration.CIR
