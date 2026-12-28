/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.MetricSpace.Polish

/-! Kolmogorov extension on a Polish state space with an arbitrary index set. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {ι E : Type*}

/-- A sequence of cylinders with compact bases has a common point whenever each
initial segment has one. A single ultrafilter keeps all coordinate limits compatible. -/
private theorem nonempty_iInter_compactBaseCylinders
    [TopologicalSpace E] [T2Space E] [Nonempty E]
    {K : ℕ → Set (ι → E)}
    (hK : ∀ n, K n ∈ closedCompactCylinders (fun _ : ι => E))
    (hfin : ∀ n : ℕ, ∃ x, ∀ k ≤ n, x ∈ K k) :
    (⋂ n, K n).Nonempty := by
  choose x hx using hfin
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let y (i : ι) := limUnder (U : Filter ℕ) (fun n => x n i)
  refine ⟨y, mem_iInter.mpr fun k => ?_⟩
  obtain ⟨J, S, _, hS, he⟩ := (mem_closedCompactCylinders _).mp (hK k)
  let p (n : ℕ) (i : J) := x n i
  have hp : S ∈ U.map p := by
    change ∀ᶠ n in (U : Filter ℕ), p n ∈ S
    refine ((eventually_ge_atTop k).filter_mono (Ultrafilter.of_le _)).mono fun n hn => ?_
    have h := hx n k hn
    rw [he, mem_cylinder] at h
    exact h
  obtain ⟨z, hz, hlim⟩ := hS.ultrafilter_le_nhds' (U.map p) hp
  have ht : Tendsto p (U : Filter ℕ) (𝓝 z) := hlim
  have hy : (fun i : J => y i) = z := by
    funext i
    exact (tendsto_pi_nhds.mp ht i).limUnder_eq
  rw [he, mem_cylinder]
  change (fun i : J => y i) ∈ S
  rwa [hy]

variable [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E] [Nonempty E]
  {P : ∀ J : Finset ι, Measure (J → E)} [∀ J, IsProbabilityMeasure (P J)]

omit [Nonempty E] in
/-- Inner regularity in a finite product gives a compact base with small lost content. -/
private theorem exists_projectiveCompactCylinder
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => E) P)
    {A : Set (ι → E)} (hA : A ∈ measurableCylinders (fun _ : ι => E))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K ∈ closedCompactCylinders (fun _ : ι => E), K ⊆ A ∧
      projectiveFamilyContent hP (A \ K) < ε := by
  obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders _).mp hA
  obtain ⟨C, hCS, hc, hsmall⟩ := hS.exists_isCompact_sdiff_lt (measure_ne_top (P J) S) hε.ne'
  refine ⟨cylinder J C,
    cylinder_mem_closedCompactCylinders (X := fun _ : ι => E) J C hc.isClosed hc,
    preimage_mono hCS, ?_⟩
  rw [sdiff_cylinder_same, projectiveFamilyContent_cylinder hP (hS.diff hc.measurableSet)]
  exact hsmall

/-- Continuity at the empty set follows by approximating the cylinders from inside
with a summable total error smaller than any proposed positive lower bound. -/
private theorem projectiveContent_tendsto_zero_polish
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => E) P)
    {A : ℕ → Set (ι → E)} (hA : ∀ n, A n ∈ measurableCylinders (fun _ : ι => E))
    (ha : Antitone A) (he : (⋂ n, A n) = ∅) :
    Tendsto (fun n => projectiveFamilyContent hP (A n)) atTop (𝓝 0) := by
  let m := projectiveFamilyContent hP
  have hanti : Antitone (fun n => m (A n)) :=
    fun i j hij => projectiveFamilyContent_mono hP (hA j) (hA i) (ha hij)
  suffices hi : (⨅ n, m (A n)) = 0 by
    rw [← hi]
    exact tendsto_atTop_iInf hanti
  by_contra hpos
  obtain ⟨δ, hδ, hε⟩ := ENNReal.exists_pos_sum_of_countable' hpos ℕ
  choose K hK hKA herr using fun n => exists_projectiveCompactCylinder hP (hA n) (hδ n)
  let D (n : ℕ) := A n \ K n
  have hD (n : ℕ) : D n ∈ measurableCylinders (fun _ : ι => E) :=
    isSetRing_measurableCylinders.sdiff_mem (hA n)
      (mem_measurableCylinders_of_mem_closedCompactCylinders (hK n))
  have hfin (n : ℕ) : ∃ x, ∀ k ≤ n, x ∈ K k := by
    have hsmall : m (accumulate D n) < m (A n) := by
      calc
        _ ≤ ∑ i ∈ Finset.range (n + 1), m (D i) := projectiveFamilyContent_iUnion_le hP hD n
        _ ≤ ∑' i, m (D i) := ENNReal.sum_le_tsum _
        _ ≤ ∑' i, δ i := ENNReal.tsum_le_tsum fun i => (herr i).le
        _ < ⨅ i, m (A i) := hε
        _ ≤ m (A n) := iInf_le _ n
    have hnot : ¬ A n ⊆ accumulate D n :=
      fun hsub => hsmall.not_ge (projectiveFamilyContent_mono hP (hA n)
        (isSetRing_measurableCylinders.accumulate_mem hD n) hsub)
    obtain ⟨x, hx, hout⟩ := not_subset.mp hnot
    refine ⟨x, fun k hk => ?_⟩
    by_contra h
    exact hout (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, ha hk hx, h⟩⟩)
  obtain ⟨x, hx⟩ := nonempty_iInter_compactBaseCylinders hK hfin
  have hxA : x ∈ ⋂ n, A n := mem_iInter.mpr fun n => hKA n (mem_iInter.mp hx n)
  rw [he] at hxA
  exact hxA

/-- Kolmogorov extension for finite-dimensional probability laws on a common Polish
state space. The measure on paths uses the product σ-algebra for any index type. -/
theorem exists_projectiveLimit_polish
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => E) P) :
    ∃ μ : Measure (ι → E), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P := by
  have hs : (projectiveFamilyContent hP).IsSigmaSubadditive := by
    refine isSigmaSubadditive_of_addContent_iUnion_eq_tsum
      isSetRing_measurableCylinders (fun f hf hu hd => ?_)
    exact addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders
      (projectiveFamilyContent hP) (fun _ _ => projectiveFamilyContent_ne_top hP)
      (fun _ => projectiveContent_tendsto_zero_polish hP) hf hu hd
  let μ : Measure (ι → E) := (projectiveFamilyContent hP).measure
    isSetSemiring_measurableCylinders generateFrom_measurableCylinders.ge hs
  have hμ : IsProjectiveLimit μ P := by
    intro J
    ext S hS
    rw [Measure.map_apply (Finset.measurable_restrict J) hS]
    change μ (cylinder J S) = P J S
    unfold μ
    rw [AddContent.measure_eq _ _ generateFrom_measurableCylinders.symm hs
      (cylinder_mem_measurableCylinders (α := fun _ : ι => E) J S hS),
      projectiveFamilyContent_cylinder hP hS]
  exact ⟨μ, hμ.isProbabilityMeasure, hμ⟩

end DufetelleMath.MeasureTheory
