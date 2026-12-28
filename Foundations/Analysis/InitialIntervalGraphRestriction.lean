/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.TimeEnergyOperator
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Restriction of the zero-trace time graph to a shorter initial interval. -/

open MeasureTheory Set intervalIntegral

namespace DufetelleMath.Analysis

private noncomputable abbrev μ (T : ℝ) := volume.restrict (Ioc 0 T)

variable {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem initialIntervalMeasure_le {τ T : ℝ} (hτT : τ ≤ T) : μ τ ≤ μ T :=
  Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hτT)

/-- Restrict an `L²` time field to a shorter initial interval. -/
noncomputable def initialIntervalLpRestriction (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {τ T : ℝ} (hτT : τ ≤ T) : Lp E 2 (μ T) →L[ℝ] Lp E 2 (μ τ) := by
  let r (f : Lp E 2 (μ T)) := ((Lp.memLp f).mono_measure (initialIntervalMeasure_le hτT)).toLp f
  have hr (f : Lp E 2 (μ T)) : r f =ᵐ[μ τ] f := MemLp.coeFn_toLp _
  let L : Lp E 2 (μ T) →ₗ[ℝ] Lp E 2 (μ τ) :=
    { toFun := r
      map_add' f g := by
        apply Lp.ext
        filter_upwards [hr (f+g), hr f, hr g, Lp.coeFn_add (r f) (r g),
          ae_mono (initialIntervalMeasure_le hτT) (Lp.coeFn_add f g)] with t hfg hf hg h₁ h₂
        rw [hfg,h₁,h₂]
        exact congrArg₂ (· + ·) hf.symm hg.symm
      map_smul' c f := by
        apply Lp.ext
        filter_upwards [hr (c • f), hr f, Lp.coeFn_smul c (r f),
          ae_mono (initialIntervalMeasure_le hτT) (Lp.coeFn_smul c f)] with t hcf hf h₁ h₂
        change (r (c • f)) t = (c • r f) t
        rw [hcf,h₁,h₂]
        exact congrArg (c • ·) hf.symm }
  exact L.mkContinuous 1 fun f => by
    change ‖r f‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (hr f)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ (initialIntervalMeasure_le hτT))

/-- The restricted field represents the original field almost everywhere
for the shorter interval's measure. -/
theorem initialIntervalLpRestriction_ae {τ T : ℝ} (hτT : τ ≤ T) (f : Lp E 2 (μ T)) :
    initialIntervalLpRestriction E hτT f =ᵐ[μ τ] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_measure (initialIntervalMeasure_le hτT))

/-- Restriction cannot increase the `L²` norm. -/
theorem norm_initialIntervalLpRestriction_apply_le {τ T : ℝ} (hτT : τ ≤ T) (f : Lp E 2 (μ T)) :
    ‖initialIntervalLpRestriction E hτT f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (initialIntervalLpRestriction_ae hτT f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ (initialIntervalMeasure_le hτT))

/-- Restrict both coordinates of the graph to an initial interval. The
primitive condition retains its zero initial trace. -/
noncomputable def zeroTraceInitialIntervalRestriction {τ T : ℝ} (hτT : τ ≤ T) (J : H →L[ℝ] E) :
    zeroTraceTimeGraph (μ := μ T) J 0 →L[ℝ] zeroTraceTimeGraph (μ := μ τ) J 0 := by
  let A := initialIntervalLpRestriction H hτT
  let B := initialIntervalLpRestriction E hτT
  let F := (A.comp (ContinuousLinearMap.fst ℝ (Lp H 2 (μ T)) (Lp E 2 (μ T)))).prod
    (B.comp (ContinuousLinearMap.snd ℝ (Lp H 2 (μ T)) (Lp E 2 (μ T))))
  refine (F.comp (zeroTraceTimeGraph (μ := μ T) J 0).subtypeL).codRestrict _ (fun g => ?_)
  change (A g.val.1,B g.val.2) ∈ zeroTraceTimeGraph (μ := μ τ) J 0
  apply (mem_zeroTraceTimeGraph J 0 _ _).mpr
  have hm : μ τ ≤ μ T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hτT)
  have he := (mem_zeroTraceTimeGraph J 0 g.val.1 g.val.2).mp g.prop
  have ha := initialIntervalLpRestriction_ae hτT g.val.1
  have hb := initialIntervalLpRestriction_ae hτT g.val.2
  filter_upwards [ae_mono hm he, ha, ae_restrict_mem (μ := volume) (s := Ioc 0 τ) measurableSet_Ioc]
    with t ht htA htI
  rw [htA, ht]
  rw [integral_of_le htI.1.le, integral_of_le htI.1.le]
  have hμT : (μ T).restrict (Ioc 0 t) = μ t :=
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right (htI.2.trans hτT))
  have hμτ : (μ τ).restrict (Ioc 0 t) = μ t :=
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right htI.2)
  rw [hμT, hμτ]
  exact integral_congr_ae (ae_mono (Measure.restrict_mono_set _ (Ioc_subset_Ioc_right htI.2)) hb.symm)

/-- The graph restriction acts by restriction of each Bochner coordinate. -/
theorem zeroTraceInitialIntervalRestriction_val {τ T : ℝ} (hτT : τ ≤ T) (J : H →L[ℝ] E)
    (g : zeroTraceTimeGraph (μ := μ T) J 0) :
    (zeroTraceInitialIntervalRestriction hτT J g).val =
      (initialIntervalLpRestriction H hτT g.val.1, initialIntervalLpRestriction E hτT g.val.2) := rfl

/-- Spatial families that agree on the initial interval yield commuting
parabolic operators under restriction of the solution and source. -/
theorem timeEnergyOperatorPath_initialIntervalRestriction {τ T : ℝ} (hτT : τ ≤ T)
    (J : H →L[ℝ] E) (A B : BoundedContinuousFunction ℝ (H →L[ℝ] E))
    (hAB : EqOn A B (Ioc 0 τ)) :
    (initialIntervalLpRestriction E hτT).comp (timeEnergyOperatorPath (μ := μ T) J 0 A) =
      (timeEnergyOperatorPath (μ := μ τ) J 0 B).comp (zeroTraceInitialIntervalRestriction hτT J) := by
  apply ContinuousLinearMap.ext
  intro g
  let r := zeroTraceInitialIntervalRestriction hτT J g
  let F := timeEnergyOperatorPath (μ := μ T) J 0 A g
  let G := timeEnergyOperatorPath (μ := μ τ) J 0 B r
  change initialIntervalLpRestriction E hτT F = G
  apply Lp.ext
  have hm : μ τ ≤ μ T := Measure.restrict_mono_set _ (Ioc_subset_Ioc_right hτT)
  have he := initialIntervalLpRestriction_ae hτT F
  have hA := ae_mono hm (timeEnergyOperatorPath_coe J 0 A g)
  have hB := timeEnergyOperatorPath_coe J 0 B r
  have hv := initialIntervalLpRestriction_ae hτT g.val.1
  have hd := initialIntervalLpRestriction_ae hτT g.val.2
  filter_upwards [he,hA,hB,hv,hd,ae_restrict_mem (μ := volume) (s := Ioc 0 τ) measurableSet_Ioc]
    with t ht htA htB hval hrate htI
  rw [ht,htA,htB]
  change A t (g.val.1 t) + g.val.2 t =
    B t (initialIntervalLpRestriction H hτT g.val.1 t) + initialIntervalLpRestriction E hτT g.val.2 t
  rw [hval,hrate,hAB htI]

/-- The inverse on a shorter initial interval depends only on the
restriction of the source there. -/
theorem timeEnergyOperatorPath_inverse_initialIntervalRestriction {τ T : ℝ} (hτT : τ ≤ T)
    (J : H →L[ℝ] E) (A B : BoundedContinuousFunction ℝ (H →L[ℝ] E))
    (hAB : EqOn A B (Ioc 0 τ))
    (hT : (timeEnergyOperatorPath (μ := μ T) J 0 A).IsInvertible)
    (hτ : (timeEnergyOperatorPath (μ := μ τ) J 0 B).IsInvertible) :
    (zeroTraceInitialIntervalRestriction hτT J).comp (timeEnergyOperatorPath (μ := μ T) J 0 A).inverse =
      (timeEnergyOperatorPath (μ := μ τ) J 0 B).inverse.comp (initialIntervalLpRestriction E hτT) := by
  let L := timeEnergyOperatorPath (μ := μ T) J 0 A
  let S := timeEnergyOperatorPath (μ := μ τ) J 0 B
  apply ContinuousLinearMap.ext
  intro f
  have hoff := DFunLike.congr_fun (timeEnergyOperatorPath_initialIntervalRestriction hτT J A B hAB) (L.inverse f)
  change initialIntervalLpRestriction E hτT (L (L.inverse f)) =
    S (zeroTraceInitialIntervalRestriction hτT J (L.inverse f)) at hoff
  rw [hT.self_apply_inverse] at hoff
  change zeroTraceInitialIntervalRestriction hτT J (L.inverse f) = S.inverse (initialIntervalLpRestriction E hτT f)
  exact (hτ.inverse_apply_eq.mpr hoff).symm

/-- Initial graph restriction is contractive in the two-coordinate graph norm. -/
theorem norm_zeroTraceInitialIntervalRestriction_apply_le {τ T : ℝ} (hτT : τ ≤ T) (J : H →L[ℝ] E)
    (g : zeroTraceTimeGraph (μ := μ T) J 0) : ‖zeroTraceInitialIntervalRestriction hτT J g‖ ≤ ‖g‖ := by
  change ‖(zeroTraceInitialIntervalRestriction hτT J g).val‖ ≤ ‖g.val‖
  rw [zeroTraceInitialIntervalRestriction_val, Prod.norm_def, Prod.norm_def]
  exact max_le_max (norm_initialIntervalLpRestriction_apply_le hτT g.val.1)
    (norm_initialIntervalLpRestriction_apply_le hτT g.val.2)

/-- Extension by zero preserves the Bochner norm and is a right inverse
of initial source restriction. -/
theorem exists_initialIntervalLpExtension {τ T : ℝ} (hτT : τ ≤ T) (f : Lp E 2 (μ τ)) :
    ∃ g : Lp E 2 (μ T), initialIntervalLpRestriction E hτT g = f ∧ ‖g‖ = ‖f‖ := by
  have hμ : (μ T).restrict (Ioc 0 τ) = μ τ :=
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hτT)
  have he : MemLp ((Ioc 0 τ).indicator (f : ℝ → E)) 2 (μ T) := by
    rw [memLp_indicator_iff_restrict measurableSet_Ioc, hμ]
    exact Lp.memLp f
  let g := he.toLp _
  have hg : g =ᵐ[μ T] (Ioc 0 τ).indicator (f : ℝ → E) := he.coeFn_toLp
  refine ⟨g, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [initialIntervalLpRestriction_ae hτT g, ae_mono (initialIntervalMeasure_le hτT) hg,
      ae_restrict_mem (μ := volume) (s := Ioc 0 τ) measurableSet_Ioc] with t h₁ h₂ ht
    rw [h₁,h₂,indicator_of_mem ht]
  · rw [Lp.norm_def, eLpNorm_congr_ae hg, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc,
      hμ, ← Lp.norm_def]

/-- A bound for the auxiliary inverse transfers to any graph quantity
that does not increase under initial interval restriction. -/
theorem timeEnergyOperatorPath_inverse_initialInterval_bound {τ T C : ℝ} (hτT : τ ≤ T)
    (J : H →L[ℝ] E) (A B : BoundedContinuousFunction ℝ (H →L[ℝ] E))
    (hAB : EqOn A B (Ioc 0 τ))
    (hT : (timeEnergyOperatorPath (μ := μ T) J 0 A).IsInvertible)
    (hτ : (timeEnergyOperatorPath (μ := μ τ) J 0 B).IsInvertible)
    (qT : zeroTraceTimeGraph (μ := μ T) J 0 → ℝ)
    (qτ : zeroTraceTimeGraph (μ := μ τ) J 0 → ℝ)
    (hq : ∀ u, qτ (zeroTraceInitialIntervalRestriction hτT J u) ≤ qT u)
    (hb : ∀ f, qT ((timeEnergyOperatorPath (μ := μ T) J 0 A).inverse f) ≤ C * ‖f‖) :
    ∀ f, qτ ((timeEnergyOperatorPath (μ := μ τ) J 0 B).inverse f) ≤ C * ‖f‖ := by
  let L := timeEnergyOperatorPath (μ := μ T) J 0 A
  let S := timeEnergyOperatorPath (μ := μ τ) J 0 B
  intro f
  obtain ⟨g,hg,hNorm⟩ := exists_initialIntervalLpExtension hτT f
  have comm := DFunLike.congr_fun
    (timeEnergyOperatorPath_inverse_initialIntervalRestriction hτT J A B hAB hT hτ) g
  change zeroTraceInitialIntervalRestriction hτT J (L.inverse g) =
    S.inverse (initialIntervalLpRestriction E hτT g) at comm
  rw [hg] at comm
  change qτ (S.inverse f) ≤ C * ‖f‖
  rw [← comm, ← hNorm]
  exact (hq (L.inverse g)).trans (hb g)

/-- The inverse on the initial interval inherits the auxiliary inverse bound
in the graph norm when both spatial families agree on that interval. -/
theorem norm_timeEnergyOperatorPath_inverse_initialInterval_le {τ T : ℝ} (hτT : τ ≤ T)
    (J : H →L[ℝ] E) (A B : BoundedContinuousFunction ℝ (H →L[ℝ] E))
    (hAB : EqOn A B (Ioc 0 τ))
    (hT : (timeEnergyOperatorPath (μ := μ T) J 0 A).IsInvertible)
    (hτ : (timeEnergyOperatorPath (μ := μ τ) J 0 B).IsInvertible) :
    ‖(timeEnergyOperatorPath (μ := μ τ) J 0 B).inverse‖ ≤
      ‖(timeEnergyOperatorPath (μ := μ T) J 0 A).inverse‖ := by
  let L := timeEnergyOperatorPath (μ := μ T) J 0 A
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L.inverse)
  exact timeEnergyOperatorPath_inverse_initialInterval_bound hτT J A B hAB hT hτ
    norm norm (norm_zeroTraceInitialIntervalRestriction_apply_le hτT J) L.inverse.le_opNorm

end DufetelleMath.Analysis
