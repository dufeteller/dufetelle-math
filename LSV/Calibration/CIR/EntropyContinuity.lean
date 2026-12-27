/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Energy
import LSV.Calibration.CIR.Suppression

/-!
# Joint continuity of Gibbs entropy by the coercive bound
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

theorem u_tendsto (w : Inputs ι) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun z => (A.slice z).u y) (𝓝 w) (𝓝 ((A.slice w).u y)) := by
  have H := A.variation w
  exact H.scale.tendsto.mul (H.raw_limit H.psi y hy)

theorem continuous_potential : Continuous A.potential := by
  apply continuous_iff_continuousAt.mpr
  intro w
  let T := w.1.val + 1
  have hp := w.1.property
  have hT : 0 < T := add_pos hp one_pos
  have H := A.variation w
  obtain ⟨B,hB,h⟩ := H.inverse_envelope 0
  let K (z : Inputs ι) := A.cap z.2.1 - (A.slice z).psi
  have hk : Continuous K := (A.cap_continuous.comp continuous_snd.fst).sub A.continuous_psi
  let L := |K w|+1
  have hl : 0 < L := by unfold L; positivity
  have ht : Continuous (fun z : Inputs ι => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hi := (hB.mul_const L).add (majorant_integrable A.P.positive hT)
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun z => (A.potential_integrable z).aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [h,hk.continuousAt.eventually (gt_mem_nhds
      (show K w < L by unfold L; linarith [le_abs_self (K w)])),
      ht.continuousAt.eventually (gt_mem_nhds (lt_add_one w.1.val))] with z hz hK ht'
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0 < y at hy
    have hu := (A.slice z).u_pos hy
    have hr := (A.slice z).raw_pos (A.slice z).psi hy
    have h₀ : (A.slice z).u y ≤ B y := by
      have hh := hz y hy
      rw [pow_zero,div_one] at hh
      exact (mul_le_of_le_one_left hr.le (A.slice z).L_le_one).trans
        ((le_mul_of_one_le_left hr.le (by linarith)).trans hh)
    have h₁ : A.z z.2.1 z.2.2 y - (A.slice z).psi ≤ L :=
      (sub_le_sub ((le_abs_self _).trans (A.bound ..)) le_rfl).trans (le_of_lt hK)
    rw [Real.norm_of_nonneg (mul_nonneg hu.le (by linarith [A.U.growth y hy.le])),Pi.add_apply]
    exact (A.coercive z (le_of_lt ht') hy).trans (add_le_add
      ((mul_le_mul_of_nonneg_left h₁ hu.le).trans (mul_le_mul_of_nonneg_right h₀ hl.le)) le_rfl)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  exact (A.u_tendsto w hy).mul_const _

theorem continuous_work : Continuous A.work := by
  unfold work
  exact (continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_snd.fst).mul (A.feature_continuous i)).sub A.continuous_psi

theorem continuous_entropy : Continuous A.entropy := by
  have he : A.entropy = fun w => (A.work w - 2*A.potential w)/w.1.val := by
    funext w
    have hp : 0 < w.1.val := w.1.property
    rw [A.work_split,add_sub_cancel_right,mul_div_cancel_left₀ _ hp.ne']
  rw [he]
  exact (A.continuous_work.sub (continuous_const.mul A.continuous_potential)).div
    (continuous_subtype_val.comp continuous_fst) (fun w => (show 0 < w.1.val from w.1.2).ne')

end Stage

end
end LSV.Calibration.CIR
