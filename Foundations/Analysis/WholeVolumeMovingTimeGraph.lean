/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WholeVolumeAffineTimeGraph

/-! Whole-line representatives for an evolution with time-dependent reference. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.Analysis

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H)
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
local notation "J" => hilbertPivotMass S

private theorem on_interval {E : Type*} [NormedAddCommGroup E] {p : ℝ → E}
    (hp : Continuous p) : MemLp p 2 τ := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hp.continuousOn (s := Icc 0 T))
  exact MemLp.of_bound hp.aestronglyMeasurable B
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hB t (Ioc_subset_Icc_self ht))

private theorem moving_extension {E : Type*} [NormedAddCommGroup E] {p b : ℝ → E}
    (hp : Continuous p) (hb : MemLp b 2 τ) :
    ∃ w : ℝ → E, MemLp w 2 volume ∧ StronglyMeasurable w ∧
      w =ᵐ[τ] (fun t => p t + b t) := by
  let f (t : ℝ) := p t + b t
  have hf : MemLp f 2 τ := (on_interval hp).add hb
  let r := (Ioc (0:ℝ) T).indicator f
  have hr : MemLp r 2 volume := (memLp_indicator_iff_restrict measurableSet_Ioc).mpr hf
  let w := hr.aestronglyMeasurable.mk r
  have h : r =ᵐ[volume] w := hr.aestronglyMeasurable.ae_eq_mk
  have ha : r =ᵐ[τ] w := ae_mono Measure.restrict_le_self h
  have he : w =ᵐ[τ] f := by
    filter_upwards [ha,ae_restrict_mem measurableSet_Ioc] with t ht ht'
    exact ht.symm.trans (indicator_of_mem ht' f)
  exact ⟨w,hr.ae_eq h,hr.aestronglyMeasurable.stronglyMeasurable_mk,he⟩

omit [CompleteSpace V] [CompleteSpace H] in
private theorem moving_primitive (p : ℝ → V) (q : ℝ → V →L[ℝ] ℝ)
    (hq : Continuous q) (hpr : ∀ t ∈ Icc 0 T, J (p t-p 0) = ∫ s in 0..t, q s)
    (g : zeroTraceTimeGraph (μ := τ) J 0)
    (w : ℝ → V →L[ℝ] ℝ) (hw : w =ᵐ[τ] fun t => q t + g.val.2 t) :
    ∀ᵐ t ∂τ, J (p t + g.val.1 t-p 0) = ∫ s in 0..t, w s := by
  have hg := (mem_zeroTraceTimeGraph J 0 g.val.1 g.val.2).mp g.property
  filter_upwards [hg,ae_restrict_mem measurableSet_Ioc] with t ht hmem
  change t ∈ Ioc 0 T at hmem
  have sub : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right hmem.2
  have he : w =ᵐ[volume.restrict (Ioc (0:ℝ) t)] fun s => q s + g.val.2 s :=
    ae_mono (Measure.restrict_mono sub le_rfl) hw
  have hi : IntegrableOn (⇑g.val.2) (Ioc (0:ℝ) t) volume :=
    ((Lp.memLp g.val.2).integrable (by norm_num)).mono_measure (Measure.restrict_mono sub le_rfl)
  have hiq := (intervalIntegrable_iff_integrableOn_Ioc_of_le hmem.1.le).mp
    (hq.intervalIntegrable (μ := volume) 0 t)
  rw [show p t+g.val.1 t-p 0 = (p t-p 0)+g.val.1 t by abel,map_add,ht,
    hpr t (Ioc_subset_Icc_self hmem),intervalIntegral.integral_of_le hmem.1.le,
    intervalIntegral.integral_of_le hmem.1.le,intervalIntegral.integral_of_le hmem.1.le]
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr sub,integral_congr_ae he,
    integral_add hiq hi]

/-- Extension of a time graph shifted by a moving reference. The state and
its dual derivative have whole-line representatives with the original trace. -/
theorem exists_wholeVolume_movingTimeGraph_representatives
    (p : ℝ → V) (q : ℝ → V →L[ℝ] ℝ) (hp : Continuous p) (hq : Continuous q)
    (hpr : ∀ t ∈ Icc 0 T, J (p t-p 0) = ∫ s in 0..t, q s)
    (g : zeroTraceTimeGraph (μ := τ) J 0) :
    let tr : C(Icc (0:ℝ) T,H) := ⟨fun t => S (p t.val) + zeroTracePivotTrace hT S g t,
      (S.continuous.comp (hp.comp continuous_subtype_val)).add (zeroTracePivotTrace hT S g).continuous⟩
    ∃ (u : Lp V 2 (volume : Measure ℝ)) (w : ℝ → V →L[ℝ] ℝ),
      MemLp w 2 volume ∧ StronglyMeasurable w ∧
      (∀ᵐ t ∂τ, J (u t-p 0) = ∫ s in 0..t, w s) ∧
      (∀ᵐ t ∂τ, tr (clampTimeInterval hT t) = S (u t)) ∧
      (u =ᵐ[τ] fun t => p t+g.val.1 t) ∧ w =ᵐ[τ] (fun t => q t+g.val.2 t) := by
  intro tr
  obtain ⟨eu,heu,_,huτ⟩ := moving_extension hp (Lp.memLp g.val.1)
  let u := heu.toLp eu
  have hue : u =ᵐ[volume] eu := heu.coeFn_toLp
  have hurestrict : u =ᵐ[τ] eu := ae_mono Measure.restrict_le_self hue
  have hu : u =ᵐ[τ] (fun t => p t + g.val.1 t) := hurestrict.trans huτ
  obtain ⟨w,hw,mw,hwτ⟩ := moving_extension hq (Lp.memLp g.val.2)
  have hpu : ∀ᵐ t ∂τ, J (u t-p 0) = ∫ s in 0..t, w s := by
    filter_upwards [hu,moving_primitive S p q hq hpr g w hwτ] with t ht he
    rwa [ht]
  have spec := zeroTracePivotTrace_spec hT S g
  have htr : ∀ᵐ t ∂τ, tr (clampTimeInterval hT t) = S (u t) := by
    have h := (mem_timeContinuousImageGraph_iff hT S (zeroTracePivotTrace hT S g) g.val.1).mp spec.2.1
    filter_upwards [h,hu,ae_restrict_mem measurableSet_Ioc] with t ht he hm
    change S (p (clampTimeInterval hT t).val) + zeroTracePivotTrace hT S g _ = _
    rw [ht,he,map_add,clampTimeInterval_apply_of_mem hT (Ioc_subset_Icc_self hm)]
  exact ⟨u,w,hw,mw,hpu,htr,hu,hwτ⟩

end DufetelleMath.Analysis
