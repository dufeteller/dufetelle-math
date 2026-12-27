/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ZeroTracePivotTraceMap
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Whole-line Bochner representatives of the time graph on a finite interval. -/

open Filter MeasureTheory Set
open scoped ENNReal Interval

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

private theorem exists_time_memLp_extension {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → E} (hf : MemLp f 2 (volume.restrict (Ioc 0 T))) :
    ∃ w : ℝ → E, MemLp w 2 volume ∧ StronglyMeasurable w ∧
      w =ᵐ[volume.restrict (Ioc 0 T)] f := by
  let r := (Ioc (0 : ℝ) T).indicator f
  have hr : MemLp r 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioc).mpr hf
  let w := hr.aestronglyMeasurable.mk r
  have h : r =ᵐ[volume] w := hr.aestronglyMeasurable.ae_eq_mk
  refine ⟨w,hr.ae_eq h,hr.aestronglyMeasurable.stronglyMeasurable_mk,?_⟩
  have ha : r =ᵐ[volume.restrict (Ioc 0 T)] w := ae_mono Measure.restrict_le_self h
  filter_upwards [ha,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  exact ht.symm.trans (indicator_of_mem ht' f)


variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A zero-trace time graph and an initial state give whole-line state and
dual data with the prescribed affine trace on the original interval. -/
theorem exists_wholeVolume_affineTimeGraph_representatives {T : ℝ} (hT : 0 ≤ T)
    (S : V →L[ℝ] H) (u₀ : V)
    (g : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) (hilbertPivotMass S) 0) :
    let τ := volume.restrict (Ioc 0 T)
    let tr := (ContinuousMap.const (Icc (0 : ℝ) T) (S u₀)) + zeroTracePivotTrace hT S g
    ∃ (u : Lp V 2 (volume : Measure ℝ)) (w : ℝ → V →L[ℝ] ℝ),
      MemLp w 2 volume ∧ StronglyMeasurable w ∧
      (∀ᵐ t ∂τ, hilbertPivotMass S (u t-u₀) = ∫ s in 0..t, w s) ∧
      (∀ᵐ t ∂τ, tr (clampTimeInterval hT t) = S (u t)) ∧
      (u =ᵐ[τ] fun t => u₀+g.val.1 t) ∧ w =ᵐ[τ] g.val.2 := by
  intro τ tr
  let J := hilbertPivotMass S
  let e (t : ℝ) := u₀+g.val.1 t
  have he : MemLp e 2 τ := (memLp_const u₀).add (Lp.memLp g.val.1)
  obtain ⟨eu,heu,_,huτ⟩ := exists_time_memLp_extension he
  let u := heu.toLp eu
  have hue : u =ᵐ[volume] eu := heu.coeFn_toLp
  have hurestrict : u =ᵐ[τ] eu := ae_mono Measure.restrict_le_self hue
  have hu : u =ᵐ[τ] e := hurestrict.trans huτ
  obtain ⟨w,hw,mw,hwτ⟩ := exists_time_memLp_extension (Lp.memLp g.val.2)
  have hpr : ∀ᵐ t ∂τ, J (u t-u₀) = ∫ s in 0..t, w s := by
    have hg := (mem_zeroTraceTimeGraph J 0 g.val.1 g.val.2).mp g.property
    filter_upwards [hg,hu,ae_restrict_mem measurableSet_Ioc] with t hgt hut ht
    change t ∈ Ioc 0 T at ht
    rw [hut,show e t-u₀ = g.val.1 t by simp [e],hgt,
      intervalIntegral.integral_of_le ht.1.le,intervalIntegral.integral_of_le ht.1.le]
    have hset : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hset]
    have hw' : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), g.val.2 s = w s :=
      ae_mono (Measure.restrict_mono hset le_rfl) hwτ.symm
    exact integral_congr_ae hw'
  have spec := zeroTracePivotTrace_spec hT S g
  have ht : ∀ᵐ t ∂τ, tr (clampTimeInterval hT t) = S (u t) := by
    have h := (mem_timeContinuousImageGraph_iff hT S (zeroTracePivotTrace hT S g) g.val.1).mp spec.2.1
    filter_upwards [h,hu] with s hs hsu
    change S u₀ + zeroTracePivotTrace hT S g (clampTimeInterval hT s) = S (u s)
    rw [hs,hsu,show e s = u₀+g.val.1 s from rfl,map_add]
  exact ⟨u,w,hw,mw,hpr,ht,hu,hwτ⟩

end DufetelleMath.Analysis
