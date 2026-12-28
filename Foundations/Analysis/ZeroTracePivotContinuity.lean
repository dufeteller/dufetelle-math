/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimePivotTraceFromPrimitives
import Foundations.Analysis.BochnerBackwardMeanPointwise
import Foundations.Analysis.TimePrimitiveLp

/-! Continuous pivot representatives for zero-trace Bochner graphs. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.Analysis

private theorem integral_backward_difference {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) (hf : LocallyIntegrable f volume) (h t : ℝ) :
    (∫ s in 0..t, f s - f (s-h)) = (∫ s in t-h..t, f s) - ∫ s in -h..0, f s := by
  have hi (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hShift := (hi (0-h) (t-h)).comp_sub_right h
  simp only [sub_add_cancel] at hShift
  rw [intervalIntegral.integral_sub (hi 0 t) hShift, intervalIntegral.integral_comp_sub_right, zero_sub,
    ← intervalIntegral.integral_interval_sub_left (hi 0 (t-h)) (hi 0 (-h)),
    ← intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 (t-h)),
    ← intervalIntegral.integral_interval_sub_left (hi 0 0) (hi 0 (-h)), intervalIntegral.integral_same]
  abel

private theorem zeroExtendedGraph_primitive {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {T : ℝ} (J : V →L[ℝ] W) (G : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) J 0) :
    let I := Ioc (0 : ℝ) T
    let μ := volume.restrict I
    let U := G.val.1
    let W₀ := G.val.2
    let U₀ := I.indicator ((Lp.aestronglyMeasurable U).mk U)
    let W₁ := I.indicator ((Lp.aestronglyMeasurable W₀).mk W₀)
    (U₀ =ᵐ[μ] U) ∧ (W₁ =ᵐ[μ] W₀) ∧ (∀ᵐ t, t ≤ T → J (U₀ t) = ∫ s in 0..t, W₁ s) := by
  intro I μ U W₀ U₀ W₁
  have hI : MeasurableSet I := measurableSet_Ioc
  have emem : ∀ᵐ t ∂μ, t ∈ I := ae_restrict_mem hI
  have eu : U₀ =ᵐ[μ] U := by
    filter_upwards [emem, (Lp.aestronglyMeasurable U).ae_eq_mk] with t ht he
    exact (Set.indicator_of_mem ht _).trans he.symm
  have ew : W₁ =ᵐ[μ] W₀ := by
    filter_upwards [emem, (Lp.aestronglyMeasurable W₀).ae_eq_mk] with t ht he
    exact (Set.indicator_of_mem ht _).trans he.symm
  have hg : ∀ᵐ t ∂μ, J (U t) = ∫ s in 0..t, W₀ s ∂μ :=
    (mem_zeroTraceTimeGraph J 0 U W₀).mp G.prop
  have hLocal : ∀ᵐ t ∂μ, J (U₀ t) = ∫ s in 0..t, W₁ s := by
    filter_upwards [hg, eu, emem] with t ht he hmem
    rw [he, ht, intervalIntegral.integral_of_le hmem.1.le, intervalIntegral.integral_of_le hmem.1.le,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hmem.2)]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hmem.2)) ew.symm)
  refine ⟨eu, ew, ?_⟩
  filter_upwards [(ae_restrict_iff' hI).mp hLocal] with t ht htT
  by_cases hp : 0 < t
  · exact ht ⟨hp,htT⟩
  · rw [show U₀ t = 0 from Set.indicator_of_notMem (fun hin : t ∈ I => hp hin.1) _,
      map_zero, intervalIntegral.integral_of_ge (le_of_not_gt hp)]
    have hz : (∫ s in Ioc t 0, W₁ s) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro s hs
      exact Set.indicator_of_notMem (fun hin : s ∈ I => (not_lt_of_ge hs.2) hin.1) _
    rw [hz, neg_zero]

/-- A Bochner state with its dual time derivative and zero initial trace
admits a continuous representative in the Hilbert pivot. -/
theorem exists_continuousPivotTrace_of_zeroTraceTimeGraph {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H)
    (G : zeroTraceTimeGraph (μ := volume.restrict (Ioc 0 T)) (hilbertPivotMass S) 0) :
    ∃ g : C(Icc (0 : ℝ) T,H), g ⟨0,le_rfl,hT⟩ = 0 ∧
      (g,G.val.1) ∈ timeContinuousImageGraph hT S ∧
      ∀ t, ‖g t‖^2 ≤ 2*‖G.val.1‖*‖G.val.2‖ := by
  let I := Ioc (0 : ℝ) T
  let μ : Measure ℝ := volume.restrict I
  let u := G.val.1
  let w := G.val.2
  let f := I.indicator ((Lp.aestronglyMeasurable u).mk u)
  let q := I.indicator ((Lp.aestronglyMeasurable w).mk w)
  let J := hilbertPivotMass S
  have hI : MeasurableSet I := measurableSet_Ioc
  have mf : StronglyMeasurable f := (Lp.aestronglyMeasurable u).stronglyMeasurable_mk.indicator hI
  have mq : StronglyMeasurable q := (Lp.aestronglyMeasurable w).stronglyMeasurable_mk.indicator hI
  have hf : MemLp f 2 volume := (memLp_indicator_iff_restrict hI).2
    ((Lp.memLp u).ae_eq (Lp.aestronglyMeasurable u).ae_eq_mk)
  have hq : MemLp q 2 volume := (memLp_indicator_iff_restrict hI).2
    ((Lp.memLp w).ae_eq (Lp.aestronglyMeasurable w).ae_eq_mk)
  obtain ⟨ef,eq,hTrace⟩ := zeroExtendedGraph_primitive J G
  change f =ᵐ[μ] u at ef
  change q =ᵐ[μ] w at eq
  change ∀ᵐ t, t ≤ T → J (f t) = ∫ s in 0..t, q s at hTrace
  have hμ : μ ≤ (1 : ℝ≥0∞) • volume := by simpa only [one_smul] using Measure.restrict_le_self
  let R := Lp.LpToLpOfMeasureLeSMul (E := V) (p := 2) ENNReal.one_ne_top hμ
  let P := Lp.LpToLpOfMeasureLeSMul (E := V →L[ℝ] ℝ) (p := 2) ENNReal.one_ne_top hμ
  have hR (z : Lp V 2 volume) : R z =ᵐ[μ] z := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ z
  have hP (z : Lp (V →L[ℝ] ℝ) 2 volume) : P z =ᵐ[μ] z := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ z
  have hf₀ : hf.toLp f =ᵐ[μ] f := ae_restrict_of_ae hf.coeFn_toLp
  have hq₀ : hq.toLp q =ᵐ[μ] q := ae_restrict_of_ae hq.coeFn_toLp
  have hResU : R (hf.toLp f) = u := Lp.ext ((hR _).trans (hf₀.trans ef))
  have hResW : P (hq.toLp q) = w := Lp.ext ((hP _).trans (hq₀.trans eq))
  let d (n : ℕ) : ℝ := 1/((n : ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hd₀ : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hd⟩
  let v (n : ℕ) (t : ℝ) := (d n)⁻¹ • (f t-f (t-d n))
  let U (n : ℕ) := R (backwardMeanLp (hf.toLp f) (d n))
  let W (n : ℕ) := P (backwardMeanLp (hq.toLp q) (d n))
  have iv (n : ℕ) : IntervalIntegrable (v n) volume 0 T := by
    have hv := (hf.sub (hf.comp_measurePreserving (measurePreserving_sub_right volume (d n)))).const_smul ((d n)⁻¹)
    have hv' := hv.locallyIntegrable (by norm_num)
    exact intervalIntegrable_iff.mpr ((hv'.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hU : Tendsto U atTop (𝓝 u) := by
    rw [← hResU]
    exact R.continuous.continuousAt.tendsto.comp ((tendsto_backwardMeanLp (hf.toLp f)).comp hd₀)
  have hW : Tendsto W atTop (𝓝 w) := by
    rw [← hResW]
    exact P.continuous.continuousAt.tendsto.comp ((tendsto_backwardMeanLp (hq.toLp q)).comp hd₀)
  have hu (n : ℕ) : U n =ᵐ[μ] fun t => ∫ s in 0..t, v n s := by
    have e : backwardMeanLp (hf.toLp f) (d n) =ᵐ[μ] fun t => (d n)⁻¹ • (∫ s in t-d n..t, f s) :=
      ae_restrict_of_ae (backwardMeanLp_ae mf hf (hd n))
    refine (hR _).trans (e.trans ?_)
    exact ae_of_all _ fun t => by
      change (d n)⁻¹ • (∫ s in t-d n..t, f s) = ∫ s in 0..t, v n s
      rw [show (∫ s in 0..t, v n s) = (d n)⁻¹ • (∫ s in 0..t, f s-f (s-d n)) from
        intervalIntegral.integral_smul _ _]
      rw [integral_backward_difference f (hf.locallyIntegrable (by norm_num))]
      have hz : (∫ s in -(d n)..0, f s) = 0 := by
        rw [intervalIntegral.integral_of_le (neg_nonpos.mpr (hd n).le)]
        exact setIntegral_eq_zero_of_forall_eq_zero fun s hs =>
          Set.indicator_of_notMem (fun hin : s ∈ I => (not_lt_of_ge hs.2) hin.1) _
      rw [hz, sub_zero]
  have hw (n : ℕ) : W n =ᵐ[μ] fun t => J (v n t) := by
    have e : backwardMeanLp (hq.toLp q) (d n) =ᵐ[μ] fun t => (d n)⁻¹ • (∫ s in t-d n..t, q s) :=
      ae_restrict_of_ae (backwardMeanLp_ae mq hq (hd n))
    refine (hP _).trans (e.trans ?_)
    filter_upwards [ae_restrict_of_ae hTrace,
      ae_restrict_of_ae ((measurePreserving_sub_right volume (d n)).quasiMeasurePreserving.ae hTrace),
      ae_restrict_mem (μ := volume) hI] with t ht hr hmem
    have hrT : t-d n ≤ T := (sub_le_self _ (hd n).le).trans hmem.2
    have hi (a b : ℝ) : IntervalIntegrable q volume a b := intervalIntegrable_iff.mpr
      (((hq.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
    change (d n)⁻¹ • (∫ s in t-d n..t, q s) = J ((d n)⁻¹ • (f t-f (t-d n)))
    rw [map_smul, map_sub, ht hmem.2, hr hrT, intervalIntegral.integral_interval_sub_left (hi 0 t) (hi 0 (t-d n))]
  exact exists_continuousPivotTrace_of_primitives hT S v iv U W u w hU hW hu hw

/-- The continuous pivot representative with zero initial value is unique,
including on the degenerate interval. -/
theorem continuousPivotTrace_unique {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℝ} (hT : 0 ≤ T) (S : V →L[ℝ] H)
    (u : Lp V 2 (volume.restrict (Ioc 0 T))) (g q : C(Icc (0 : ℝ) T,H))
    (hg₀ : g ⟨0,le_rfl,hT⟩ = 0) (hq₀ : q ⟨0,le_rfl,hT⟩ = 0)
    (hg : (g,u) ∈ timeContinuousImageGraph hT S)
    (hq : (q,u) ∈ timeContinuousImageGraph hT S) : g = q := by
  ext t
  rcases hT.eq_or_lt with h | h
  · have ht : t = ⟨0,le_rfl,hT⟩ := Subtype.ext (le_antisymm (t.prop.2.trans h.ge) t.prop.1)
    rw [ht,hg₀,hq₀]
  · let G (s : ℝ) := g (clampTimeInterval hT s)
    let Q (s : ℝ) := q (clampTimeInterval hT s)
    have hG : Continuous G := g.continuous.comp (clampTimeInterval hT).continuous
    have hQ : Continuous Q := q.continuous.comp (clampTimeInterval hT).continuous
    have he : G =ᵐ[volume.restrict (Ioo 0 T)] Q := by
      rw [restrict_Ioo_eq_restrict_Ioc]
      exact ((mem_timeContinuousImageGraph_iff hT S g u).1 hg).trans
        ((mem_timeContinuousImageGraph_iff hT S q u).1 hq).symm
    have hEq := (Measure.eqOn_Ioo_of_ae_eq volume he hG.continuousOn hQ.continuousOn).closure hG hQ
    rw [closure_Ioo h.ne] at hEq
    have ht := hEq t.prop
    change g (clampTimeInterval hT t) = q (clampTimeInterval hT t) at ht
    simpa only [clampTimeInterval_apply_of_mem hT t.prop, Subtype.coe_eta] using ht

end DufetelleMath.Analysis
