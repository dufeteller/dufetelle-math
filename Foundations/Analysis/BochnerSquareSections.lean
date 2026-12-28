/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.BochnerSquareSectionNorm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Bases

/-! Reconstruction of nested square-integrable Bochner fields from joint representatives. -/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.Analysis

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] {τ : Measure α} {μ : Measure β} [SFinite μ]

private theorem measurable_section_eLpNorm {f : α × β → E} (hf : StronglyMeasurable f) :
    Measurable (fun t => eLpNorm (fun x => f (t,x)) 2 μ) := by
  let h (z : α × β) := ‖f z‖ₑ ^ (2 : ℝ)
  have hh : Measurable h := (ENNReal.continuous_rpow_const (y := 2)).measurable.comp hf.enorm
  have he (t : α) : eLpNorm (fun x => f (t,x)) 2 μ =
      (∫⁻ x, h (t,x) ∂μ) ^ (1/2 : ℝ) := by
    have ht : AEStronglyMeasurable (fun x => f (t,x)) μ :=
      (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable
    simpa only [ENNReal.toReal_ofNat,h] using
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) ht
  simp_rw [he]
  exact (ENNReal.continuous_rpow_const (y := 1/2)).measurable.comp hh.lintegral_prod_right'

private theorem stronglyMeasurable_of_measurable_dist {Y : Type*} [MetricSpace Y]
    [SecondCountableTopology Y] {g : α → Y} (h : ∀ y, Measurable (fun t => dist (g t) y)) :
    StronglyMeasurable g := by
  classical
  let _ : MeasurableSpace Y := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  apply Measurable.stronglyMeasurable
  apply measurable_of_isOpen
  intro U hU
  choose r hr hB using Metric.isOpen_iff.mp hU
  let B (y : Y) := if hy : y ∈ U then Metric.ball y (r y hy) else ∅
  have hN (y : Y) (hy : y ∈ U) : B y ∈ 𝓝[U] y := by
    rw [show B y = Metric.ball y (r y hy) from dite_eq_left hy]
    exact mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (hr y hy))
  obtain ⟨s,hs,hsC,hsU⟩ := countable_cover_nhdsWithin hN
  have he : U = ⋃ y ∈ s, B y := le_antisymm hsU (iUnion₂_subset fun y hy => by
    rw [show B y = Metric.ball y (r y (hs hy)) from dite_eq_left (hs hy)]
    exact hB y (hs hy))
  rw [he,preimage_iUnion₂]
  apply MeasurableSet.biUnion hsC
  intro y hy
  rw [show B y = Metric.ball y (r y (hs hy)) from dite_eq_left (hs hy)]
  exact measurableSet_lt (h y) measurable_const

/-- A square-integrable jointly measurable field determines nested Bochner sections.
The norm is exactly the joint square norm and the section identities share a full set of times. -/
theorem exists_bochnerSquareSections [SFinite τ] [SecondCountableTopology (Lp E 2 μ)]
    (f : α × β → E) (hf : StronglyMeasurable f) (hLp : MemLp f 2 (τ.prod μ)) :
    ∃ u : Lp (Lp E 2 μ) 2 τ, ‖u‖ₑ = eLpNorm f 2 (τ.prod μ) ∧
      ∀ᵐ t ∂τ, (fun x => f (t,x)) =ᵐ[μ] u t := by
  classical
  let U (t : α) : Lp E 2 μ :=
    if h : MemLp (fun x => f (t,x)) 2 μ then h.toLp _ else 0
  have hrep (t : α) (h : MemLp (fun x => f (t,x)) 2 μ) :
      U t =ᵐ[μ] fun x => f (t,x) := by
    rw [show U t = h.toLp _ from dite_eq_left h]
    exact h.coeFn_toLp
  have sm (t : α) : StronglyMeasurable (fun x => f (t,x)) := hf.comp_measurable measurable_prodMk_left
  have hU : StronglyMeasurable U := by
    apply stronglyMeasurable_of_measurable_dist
    intro g
    let B := {t : α | eLpNorm (fun x => f (t,x)) 2 μ < ∞}
    let d (t : α) := (eLpNorm (fun x => f (t,x)-g x) 2 μ).toReal
    have hm : Measurable d := (measurable_section_eLpNorm (μ := μ)
      (hf.sub ((Lp.stronglyMeasurable g).comp_measurable measurable_snd))).ennreal_toReal
    have hb : MeasurableSet B := measurableSet_lt (measurable_section_eLpNorm hf) measurable_const
    have he : (fun t => dist (U t) g) = B.piecewise d (fun _ => ‖g‖) := by
      funext t
      by_cases h : t ∈ B
      · rw [piecewise_eq_of_mem _ _ _ h,dist_eq_norm,Lp.norm_def]
        apply congrArg ENNReal.toReal
        apply eLpNorm_congr_ae
        exact (Lp.coeFn_sub (U t) g).trans ((hrep t h).sub EventuallyEq.rfl)
      · have hn : ¬ MemLp (fun x => f (t,x)) 2 μ := fun h' => h h'
        rw [piecewise_eq_of_notMem _ _ _ h,show U t = 0 from dite_eq_right hn,dist_zero_left]
    rw [he]
    exact hm.piecewise hb measurable_const
  have ha : ∀ᵐ t ∂τ, U t =ᵐ[μ] fun x => f (t,x) := by
    have hI := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hLp
    filter_upwards [hI.prod_right_ae] with t ht
    exact hrep t ((memLp_two_iff_integrable_sq_norm (sm t).aestronglyMeasurable).mpr ht)
  have he : eLpNorm U 2 τ = eLpNorm f 2 (τ.prod μ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hU.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat]
    have hm : Measurable (fun z => ‖f z‖ₑ ^ (2 : ℝ)) :=
      (ENNReal.continuous_rpow_const (y := 2)).measurable.comp hf.enorm
    rw [lintegral_prod _ hm.aemeasurable]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ha] with t ht
    rw [← lintegral_enorm_pow_two_eq_lp (U t)]
    exact lintegral_congr_ae (ht.mono fun x hx => congrArg (fun y : E => ‖y‖ₑ ^ (2 : ℝ)) hx)
  have hLU : MemLp U 2 τ := he.trans_lt hLp
  refine ⟨hLU.toLp U,(Lp.enorm_toLp hLU).trans he,?_⟩
  filter_upwards [ha,hLU.coeFn_toLp] with t ht hu
  rw [hu]
  exact ht.symm

end DufetelleMath.Analysis
