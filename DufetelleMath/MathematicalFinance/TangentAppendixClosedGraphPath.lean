/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.TangentAppendixClosedTimeIncrement

/-! The exact weighted energy primitive of the higher closed time graph. -/

open Filter MeasureTheory Set LSV intervalIntegral

namespace DufetelleMath.MathematicalFinance

private noncomputable abbrev H (k : ℕ) := periodicSobolevHn 1 1 k
private noncomputable abbrev timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1300000 in
/-- Extend the value and weak time derivative of the higher time graph
to whole-line square-integrable representatives. The primitive
relation and intermediate Sobolev trace hold on the physical interval. -/
theorem exists_periodicHigherEnergyGraph_wholeLine_representatives {T : ℝ} (hT : 0 ≤ T)
    (s : ℕ) (u : periodicHigherEnergyGraph 1 1 T s) :
    let tr := fun t => periodicHigherContinuousTrace hT s u (Analysis.clampTimeInterval hT t)
    let R : H (s+2) →L[ℝ] H (s+1) := periodicSobolevHnRestrict 1 1 (Nat.le_succ (s+1))
    let J : H (s+2) →L[ℝ] H s := periodicSobolevHnRestrict 1 1 (Nat.le_add_right s 2)
    ∃ (v : Lp (H (s+2)) 2 (volume : Measure ℝ)) (dv : ℝ → H s),
      MemLp dv 2 volume ∧ StronglyMeasurable dv ∧
      (v : ℝ → H (s+2)) =ᵐ[timeMeasure T] u.val.1 ∧ dv =ᵐ[timeMeasure T] u.val.2 ∧
      (∀ᵐ t ∂timeMeasure T, J (v t) = ∫ r in 0..t, dv r) ∧
      (∀ᵐ t ∂timeMeasure T, tr t = R (v t)) := by
  intro tr R J
  let I := Ioc (0 : ℝ) T
  have hI : MeasurableSet I := measurableSet_Ioc
  let v₀ := u.val.1
  let dv₀ := u.val.2
  have mV₀ := Lp.aestronglyMeasurable v₀
  have mDV₀ := Lp.aestronglyMeasurable dv₀
  let vExt := I.indicator (mV₀.mk v₀)
  let dv := I.indicator (mDV₀.mk dv₀)
  have hV : MemLp vExt 2 volume :=
    (memLp_indicator_iff_restrict hI).mpr ((Lp.memLp v₀).ae_eq mV₀.ae_eq_mk)
  have hDV : MemLp dv 2 volume :=
    (memLp_indicator_iff_restrict hI).mpr ((Lp.memLp dv₀).ae_eq mDV₀.ae_eq_mk)
  let v := hV.toLp vExt
  have emem : ∀ᵐ t ∂timeMeasure T, t ∈ I := ae_restrict_mem hI
  have ev : (v : ℝ → H (s+2)) =ᵐ[timeMeasure T] v₀ := by
    filter_upwards [ae_mono Measure.restrict_le_self hV.coeFn_toLp, emem, mV₀.ae_eq_mk] with t eh ht hv
    exact eh.trans ((indicator_of_mem ht _).trans hv.symm)
  have edv : dv =ᵐ[timeMeasure T] dv₀ := by
    filter_upwards [emem, mDV₀.ae_eq_mk] with t ht he
    exact (indicator_of_mem ht _).trans he.symm
  have wGraph : ∀ᵐ t ∂timeMeasure T, J (v₀ t) = ∫ s in 0..t, dv₀ s ∂timeMeasure T :=
    (Analysis.mem_zeroTraceTimeGraph J 0 v₀ dv₀).mp u.prop
  have wDer : ∀ᵐ t ∂timeMeasure T, J (v t) = ∫ s in 0..t, dv s := by
    filter_upwards [ev, wGraph, emem] with t hv he ht
    rw [hv, he, intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right ht.2)]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right ht.2)) edv.symm)
  have wt : ∀ᵐ t ∂timeMeasure T, tr t = R (v t) := by
    filter_upwards [(periodicHigherContinuousTrace_spec hT s u).2, ev] with t h₁ h₂
    exact h₁.trans (congrArg R h₂.symm)
  exact ⟨v, dv, hDV, mDV₀.stronglyMeasurable_mk.indicator hI, ev, edv, wDer, wt⟩

noncomputable section

local instance graphSourceDualNorm (s : ℕ) : NormedAddCommGroup (H s →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H s) ℝ inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

local instance graphSourceFormNorm (s : ℕ) : NormedAddCommGroup (H (s+2) →L[ℝ] H s →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ (H (s+2)) (H s →L[ℝ] ℝ) inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

private theorem measurable_operator_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure ℝ} (A : ℝ → E →L[ℝ] F) (u : ℝ → E)
    (mA : AEStronglyMeasurable A μ) (mu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t => A t (u t)) μ := by
  let eval : ((E →L[ℝ] F) × E) → F := fun p => p.1 p.2
  have cEval : Continuous eval := isBoundedBilinearMap_apply.continuous
  exact cEval.comp_aestronglyMeasurable (mA.prodMk mu)

private theorem integrable_measurable_bilinear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure ℝ) (B : ℝ → E →L[ℝ] F →L[ℝ] ℝ) (u : ℝ → E) (f : ℝ → F)
    (C : ℝ) (mB : AEStronglyMeasurable B μ) (hC : ∀ᵐ t ∂μ, ‖B t‖ ≤ C)
    (hu : MemLp u 2 μ) (hf : MemLp f 2 μ) : Integrable (fun t => B t (u t) (f t)) μ := by
  let X (t : ℝ) := B t (u t)
  have mX : AEStronglyMeasurable X μ := measurable_operator_apply B u mB hu.aestronglyMeasurable
  have m : AEStronglyMeasurable (fun t => X t (f t)) μ :=
    measurable_operator_apply X f mX hf.aestronglyMeasurable
  have int : Integrable (fun t => C * (‖u t‖ * ‖f t‖)) μ :=
    (hu.norm.integrable_mul hf.norm).const_mul C
  refine int.mono' m ?_
  filter_upwards [hC] with t ht
  calc
    ‖X t (f t)‖ ≤ ‖B t‖ * ‖u t‖ * ‖f t‖ := (B t).le_opNorm₂ (u t) (f t)
    _ = ‖B t‖ * (‖u t‖ * ‖f t‖) := mul_assoc _ _ _
    _ ≤ C * (‖u t‖ * ‖f t‖) :=
      mul_le_mul_of_nonneg_right ht (mul_nonneg (norm_nonneg _) (norm_nonneg _))

set_option maxHeartbeats 1300000 in
/-- The actual weighted weak source test is integrable on the physical
interval for square-integrable states and sources. -/
theorem integrable_tangentAppendixClosedSourceTest (s : ℕ) (T : ℝ)
    (d : ℝ → TorusLSVData) (hy : ∀ t, (d t).Ly = 1) (hd : TangentPrimitiveContinuity d)
    (u : ℝ → H (s+2)) (f : ℝ → H s)
    (hu : MemLp u 2 (timeMeasure T)) (hf : MemLp f 2 (timeMeasure T)) :
    Integrable (fun t => tangentAppendixClosedSourceTest (d t) s (u t) (f t)) (timeMeasure T) := by
  let B (t : ℝ) := tangentAppendixClosedSourceForm s (tangentAppendixClosedWeight (d t))
    (tangentAppendixClosedWeightDerivative (d t) 0) (tangentAppendixClosedWeightDerivative (d t) 1)
  have cB : Continuous B := continuous_tangentAppendixClosedPhysicalSourceForm s d hy hd
  have mB : AEStronglyMeasurable B (timeMeasure T) := cB.aestronglyMeasurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) T) cB.continuousOn
  have aeC : ∀ᵐ t ∂timeMeasure T, ‖B t‖ ≤ C := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 T) measurableSet_Ioc] with t ht
    exact hC t (Ioc_subset_Icc_self ht)
  have ii := integrable_measurable_bilinear (E := H (s+2)) (F := H s) (timeMeasure T) B u f C mB aeC hu hf
  exact ii.congr (ae_of_all _ fun t => tangentAppendixClosedSourceForm_apply (d t) s (u t) (f t))

private theorem energy_continuous_along_path {V W Y : Type*}
    [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace Y]
    (Q : W × Y → ℝ) (cQ : Continuous Q) (w : V → W) (u : V → Y)
    (cw : Continuous w) (cu : Continuous u) :
    Continuous (fun t => Q (w t, u t)) :=
  cQ.comp' (cw.prodMk cu)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
/-- The weighted energy of the actual zero-trace time graph is the
primitive of the weak derivative pairing and the weight term, including
the two endpoints of the physical interval. -/
theorem tangentAppendixClosedEnergy_eq_integral_on_graph {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
    (d : ℝ → TorusLSVData) (hx : ∀ t, (d t).Lx = 1) (hy : ∀ t, (d t).Ly = 1) (hd : TangentPrimitiveContinuity d)
    (dw : ℝ → BoundedContinuousFunction (ℝ × ℝ) ℝ) (cdw : Continuous dw)
    (hw : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r => tangentAppendixClosedWeight (d r)) (dw t) t)
    (C : ℝ) (hC : ∀ t ∈ Ioo 0 T, ‖dw t‖ ≤ C) (u : periodicHigherEnergyGraph 1 1 T s) :
    let tr := fun t => periodicHigherContinuousTrace hT s u (Analysis.clampTimeInterval hT t)
    let E := fun t => tangentAppendixClosedEnergy (s+1) (tangentAppendixClosedWeight (d t)) (tr t)
    let e := fun t => 2 * tangentAppendixClosedSourceTest (d t) s (u.val.1 t) (u.val.2 t) +
      tangentAppendixClosedEnergy (s+1) (dw t) (tr t)
    IntervalIntegrable e volume 0 T ∧ E 0 = 0 ∧ ∀ t ∈ Icc 0 T, E t = ∫ r in 0..t, e r := by
  intro tr E e
  let S (t : ℝ) := tangentAppendixClosedSourceTest (d t) s (u.val.1 t) (u.val.2 t)
  let W (t : ℝ) := tangentAppendixClosedEnergy (s+1) (dw t) (tr t)
  let Φ := periodicHigherContinuousTrace hT s u
  have ctr : Continuous tr := Φ.continuous.comp (Analysis.clampTimeInterval hT).continuous
  have cw := continuous_tangentAppendixClosedWeight d hy hd
  let Q := fun p : BoundedContinuousFunction (ℝ × ℝ) ℝ × H (s+1) =>
    tangentAppendixClosedEnergy (s+1) p.1 p.2
  have cQ : Continuous Q := continuous_tangentAppendixClosedEnergy_joint (s+1)
  have cE : Continuous E := energy_continuous_along_path Q cQ
    (fun t => tangentAppendixClosedWeight (d t)) tr cw ctr
  have cW : Continuous W := energy_continuous_along_path Q cQ dw tr cdw ctr
  have iS : IntegrableOn S (Ioc 0 T) :=
    integrable_tangentAppendixClosedSourceTest s T d hy hd u.val.1 u.val.2 (Lp.memLp _) (Lp.memLp _)
  have iW : IntegrableOn W (Ioc 0 T) := cW.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ie : IntervalIntegrable e volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr ((iS.const_mul 2).add iW)
  have tr₀ : tr 0 = 0 := by
    change Φ (Analysis.clampTimeInterval hT 0) = 0
    rw [Analysis.clampTimeInterval_apply_of_mem hT (left_mem_Icc.mpr hT)]
    exact (periodicHigherContinuousTrace_spec hT s u).1
  have E₀ : E 0 = 0 := by
    change tangentAppendixClosedEnergy (s+1) _ (tr 0) = 0
    simp [tr₀, tangentAppendixClosedEnergy]
  obtain ⟨v, dv, hDV, mDV, hv, hdv, hvprim, hvtr⟩ :=
    exists_periodicHigherEnergyGraph_wholeLine_representatives hT s u
  have interior (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
      E b - E a = ∫ r in a..b, e r := by
    have eq := tangentAppendixClosedEnergy_interval_identity s ha hab hb d hx hy hd dw hw C hC
      v hDV mDV tr ctr hvprim hvtr
    have sub : Ioc a b ⊆ Ioc 0 T := fun t ht => ⟨ha.trans ht.1, ht.2.trans hb.le⟩
    have heq : ∀ᵐ t ∂volume.restrict (Ioc a b),
        tangentAppendixClosedSourceTest (d t) s (v t) (dv t) = S t := by
      filter_upwards [ae_mono (Measure.restrict_mono_set _ sub) hv,
        ae_mono (Measure.restrict_mono_set _ sub) hdv] with t h₁ h₂
      change v t = u.val.1 t at h₁
      change dv t = u.val.2 t at h₂
      change tangentAppendixClosedSourceTest (d t) s (v t) (dv t) =
        tangentAppendixClosedSourceTest (d t) s (u.val.1 t) (u.val.2 t)
      rw [h₁, h₂]
    rw [integral_of_le hab]
    change E b - E a = ∫ t in Ioc a b, 2 * S t + W t
    rw [MeasureTheory.integral_add ((iS.mono_set sub).const_mul 2) (iW.mono_set sub), MeasureTheory.integral_const_mul]
    change E b - E a = 2 * (∫ t in Ioc a b, S t) + ∫ t in Ioc a b, W t
    exact eq.trans (congrArg (fun r => 2 * r + ∫ t in Ioc a b, W t) (integral_congr_ae heq))
  refine ⟨ie, E₀, fun t ht => ?_⟩
  have H := Analysis.eq_integral_of_eq_increment_interior hT E e cE.continuousOn ie interior t ht
  simpa only [E₀, sub_zero] using H

end

end DufetelleMath.MathematicalFinance
