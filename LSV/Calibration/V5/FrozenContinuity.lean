/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ScalarBound
import LSV.ScalarFrozenGaussianSpatialContinuity

/-!
# Continuity in the arrival date and terminal price

In the defect the coefficient evaluated at the departure date is
spatially continuous. The varying arrival date occurs only through the
integrated variance. No continuity of the coefficient in time is required.
-/

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology NNReal
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LSV.Calibration.V5
noncomputable section

variable {a : ℝ × ℝ → ℝ} {T s : ℝ} {X : Type*} [TopologicalSpace X]
  {t y : X → ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

namespace Elliptic
variable (H : Elliptic a T) (hs : 0 ≤ s)
  (ht : Continuous t) (hy : Continuous y) (hi : ∀ z, t z ∈ Ioc s T)

include H hs ht hy hi in
theorem variance_continuous : Continuous (fun z => scalarFrozenVariance a s (t z) (y z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hsT := (hi z).1.le.trans (hi z).2
  have hp := scalarFrozenVariance_intervalIntegrable a H.measurable s T (y z) H.lo H.hi hsT
    (fun u hu => H.bounds u ⟨hs.trans hu.1,hu.2⟩ _)
  have hc : Continuous (fun w => scalarFrozenVariance a s (t w) (y z)) :=
    (intervalIntegral.continuousOn_primitive_interval' hp left_mem_uIcc).comp_continuous ht
      (fun w => Icc_subset_uIcc (Ioc_subset_Icc_self (hi w)))
  have hlim := tendsto_iff_dist_tendsto_zero.mp (hc.tendsto z)
  have h₁ : Tendsto (fun w => H.K.toReal * (t w - s) * dist (y w) (y z)) (𝓝 z) (𝓝 0) := by
    simpa using! ((((ht.sub continuous_const).const_mul H.K.toReal).mul
      (hy.dist (continuous_const (y := y z)))).tendsto z : Tendsto
        (fun w => H.K.toReal * (t w - s) * dist (y w) (y z)) (𝓝 z) _)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun w => ?_)
    (by simpa only [add_zero] using h₁.add hlim)
  have hl := scalarFrozenVariance_lipschitz a H.measurable s (t w) H.lo H.hi (hi w).1.le
    (fun u hu => H.bounds u ⟨hs.trans hu.1,hu.2.trans (hi w).2⟩) H.K
    (fun u hu => H.lip u ⟨hs.trans hu.1,hu.2.trans (hi w).2⟩)
  have hd := hl.dist_le_mul (y w) (y z)
  rw [NNReal.coe_mul,Real.coe_toNNReal _ (sub_nonneg.mpr (hi w).1.le)] at hd
  exact (dist_triangle _ _ _).trans (add_le_add hd le_rfl)

include H hs ht hy hi in
theorem frozen_continuous (x : ℝ) :
    Continuous (fun z => scalarTerminalFrozenGaussian a s (t z) x (y z)) := by
  have hA := H.variance_continuous hs ht hy hi
  have hp (z : X) : 0 < scalarFrozenVariance a s (t z) (y z) :=
    scalarFrozenVariance_pos a H.measurable _ _ _ H.lo H.hi (hi z).1 H.positive
      (fun u hu => H.bounds u ⟨hs.trans hu.1,hu.2.trans (hi z).2⟩ _)
  simp only [scalarTerminalFrozenGaussian,gaussianPDFReal,Real.coe_toNNReal _ (hp _).le]
  apply Continuous.mul
  · exact ((continuous_const : Continuous (fun _ : X => (2*Real.pi:ℝ))).mul hA).sqrt.inv₀
      (fun z => (sqrt_pos.mpr (mul_pos (by positivity) (hp z))).ne')
  exact continuous_exp.comp (((continuous_const.sub (hy.add (hA.div_const 2))).pow 2).neg.div
    (continuous_const.mul hA) (fun z => (mul_pos (by norm_num) (hp z)).ne'))

include H hs ht hy hi in
theorem defect_continuous (x : ℝ) :
    Continuous (fun z => scalarTerminalDefect a s (t z) x (y z)) := by
  have hA := H.variance_continuous hs ht hy hi
  have hp (z : X) : 0 < scalarFrozenVariance a s (t z) (y z) :=
    scalarFrozenVariance_pos a H.measurable _ _ _ H.lo H.hi (hi z).1 H.positive
      (fun u hu => H.bounds u ⟨hs.trans hu.1,hu.2.trans (hi z).2⟩ _)
  have hG := H.frozen_continuous hs ht hy hi x
  have hz := (continuous_const (y := x)).sub (hy.add (hA.div_const 2))
  have hfirst := (hz.neg.div hA (fun z => (hp z).ne')).mul hG
  have hsecond := (((hz.pow 2).div (hA.pow 2) (fun z => pow_ne_zero _ (hp z).ne')).sub
    ((continuous_const (y := (1:ℝ))).div hA (fun z => (hp z).ne'))).mul hG
  by_cases hn : Nonempty X
  · obtain ⟨z⟩ := hn
    have hc := (H.lip s ⟨hs,(hi z).1.le.trans (hi z).2⟩).continuous
    exact (((continuous_const (y := a (s,x))).sub (hc.comp hy)).div_const 2).mul
      (hsecond.sub hfirst)
  exact continuous_iff_continuousAt.mpr fun z => False.elim (hn ⟨z⟩)

variable [FirstCountableTopology X]

attribute [local irreducible] scalarTerminalFrozenGaussian scalarTerminalDefect

include H ht hy in
theorem leading_continuous (Q : ℝ → ProbabilityMeasure ℝ) (hi : ∀ z, t z ∈ Ioc 0 T) :
    Continuous (fun z => leading a Q (t z,y z)) := by
  let k (z : X) := H.first * gaussianHeight H.v * (t z)^(-(1/2:ℝ))
  have hk : Continuous k := continuous_const.mul (ht.rpow_const (fun z => Or.inl (hi z).1.ne'))
  apply continuous_iff_continuousAt.mpr
  intro z
  have hm (w : X) : Measurable (fun x => scalarTerminalFrozenGaussian a 0 (t w) x (y w)) :=
    (scalarTerminalFrozenGaussian_joint_measurable a H.measurable).comp
      ((measurable_const (a := ((0:ℝ),t w))).prodMk (measurable_id.prodMk measurable_const))
  refine continuousAt_of_dominated (F := fun w x => scalarTerminalFrozenGaussian a 0 (t w) x (y w))
    (.of_forall fun w => (hm w).aestronglyMeasurable) ?_ (integrable_const (k z+1))
    (ae_of_all _ fun x => (H.frozen_continuous le_rfl ht hy hi x).continuousAt)
  filter_upwards [hk.continuousAt.eventually (gt_mem_nhds (show k z < k z+1 by linarith))] with w hw
  refine ae_of_all _ fun x => le_trans ?_ hw.le
  let ν : ProbabilityMeasure ℝ := ⟨Measure.dirac x,by infer_instance⟩
  have h := (H.leading_slice (fun _ => ν) (hi w)).bound (y w)
  simpa only [leading,ν,ProbabilityMeasure.coe_mk,integral_dirac,Real.norm_eq_abs] using h

include H hs ht hy hi in
theorem defect_law_continuous (Q : ℝ → ProbabilityMeasure ℝ) :
    Continuous (fun z => scalarTerminalDefectLaw Q a (t z) (s,y z)) := by
  let k (z : X) := H.error*(t z-s)^(-(1/2:ℝ))*gaussianHeight H.v*(t z-s)^(-(1/2:ℝ))
  have hr := (ht.sub (continuous_const (y := s))).rpow_const (p := -(1/2:ℝ))
    (fun z => Or.inl (sub_pos.mpr (hi z).1).ne')
  have hk : Continuous k := ((continuous_const.mul hr).mul continuous_const).mul hr
  apply continuous_iff_continuousAt.mpr
  intro z
  have hm (w : X) : Measurable (fun x => scalarTerminalDefect a s (t w) x (y w)) :=
    (scalarTerminalDefect_joint_measurable a H.measurable).comp
      ((measurable_const (a := (s,t w))).prodMk (measurable_id.prodMk measurable_const))
  refine continuousAt_of_dominated (F := fun w x => scalarTerminalDefect a s (t w) x (y w))
    (.of_forall fun w => (hm w).aestronglyMeasurable) ?_ (integrable_const (k z+1))
    (ae_of_all _ fun x => (H.defect_continuous hs ht hy hi x).continuousAt)
  filter_upwards [hk.continuousAt.eventually (gt_mem_nhds (show k z < k z+1 by linarith))] with w hw
  exact ae_of_all _ fun x => ((H.defect_slice hs (hi w).1 (hi w).2 (y w)).bound x).trans hw.le

end Elliptic
end
end LSV.Calibration.V5
