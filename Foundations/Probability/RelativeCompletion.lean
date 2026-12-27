/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.LocalProperty

/-!
# Relative completion of filtrations

Complete each filtration sigma-algebra inside a fixed ambient measurable
space. Independence and the local martingale property can be transferred
using the same ambient law.
-/

open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Completion relative to the fixed ambient sigma-algebra: its sets are
ambient-measurable sets equal almost everywhere to a set in m. This adds all
ambient-measurable null sets without replacing the underlying measure space. -/
def relativeAeSigma {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[mΩ] s ∧ ∃ u : Set Ω,MeasurableSet[m] u ∧ s=ᵐ[μ]u
  measurableSet_empty := ⟨@MeasurableSet.empty Ω mΩ,∅,
    @MeasurableSet.empty Ω m,Filter.EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro s ⟨hs,u,hu,he⟩
    refine ⟨hs.compl,uᶜ,hu.compl,?_⟩
    filter_upwards [he] with ω hω
    simp only [mem_compl_iff,hω]
  measurableSet_iUnion := by
    intro f hf
    choose hm u hu he using hf
    refine ⟨MeasurableSet.iUnion hm,⋃ n,u n,MeasurableSet.iUnion hu,?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hω
    simp only [mem_iUnion]
    simp_rw [hω]

theorem relativeAeSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (m : MeasurableSpace Ω) : @relativeAeSigma Ω mΩ μ m ≤ mΩ :=
  fun _ hs => hs.1

theorem le_relativeAeSigma {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (m : MeasurableSpace Ω) (hm : m ≤ mΩ) : m ≤ @relativeAeSigma Ω mΩ μ m :=
  fun s hs => ⟨hm s hs,s,hs,Filter.EventuallyEq.rfl⟩

theorem relativeAeSigma_mono {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {m n : MeasurableSpace Ω} (hmn : m ≤ n) :
    @relativeAeSigma Ω mΩ μ m ≤ @relativeAeSigma Ω mΩ μ n := by
  rintro s ⟨hs,u,hu,he⟩
  exact ⟨hs,u,hmn u hu,he⟩

/-- A measurable real variable with an m-measurable almost-sure version
is exactly measurable for the relative completion of m. -/
theorem measurable_relativeAeSigma_of_aestronglyMeasurable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (m : MeasurableSpace Ω)
    (f : Ω → ℝ) (hf : @Measurable Ω ℝ mΩ inferInstance f) (ha : AEStronglyMeasurable[m] f μ) :
    Measurable[@relativeAeSigma Ω mΩ μ m] f := by
  obtain ⟨g,hg,he⟩ := ha
  intro s hs
  refine ⟨hf hs,g ⁻¹' s,hg.measurable hs,?_⟩
  filter_upwards [he] with ω hω
  simp only [mem_preimage,hω]

/-- Relative completion at each time, using null sets of the ambient law
rather than null sets of the trimmed law at that time. -/
def relativeCompletedFiltration {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) :
    Filtration ι (inferInstance : MeasurableSpace Ω) where
  seq t := relativeAeSigma μ (ℱ t)
  mono' _ _ h := relativeAeSigma_mono μ (ℱ.mono h)
  le' t := relativeAeSigma_le μ (ℱ t)

theorem le_relativeCompletedFiltration {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Preorder ι] (μ : Measure Ω)
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (t : ι) :
    ℱ t≤relativeCompletedFiltration μ ℱ t := le_relativeAeSigma μ (ℱ t) (ℱ.le t)

/-- Independence survives relative completion of the past sigma-algebra. -/
theorem indep_relativeAeSigma_left {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (m n : MeasurableSpace Ω) (hi : Indep m n μ) :
    Indep (@relativeAeSigma Ω mΩ μ m) n μ := by
  apply (Indep_iff _ _ μ).mpr
  rintro s t ⟨hs,u,hu,he⟩ ht
  have hμs : μ s=μ u := measure_congr he
  have hμst : μ (s∩t)=μ (u∩t) := by
    apply measure_congr
    filter_upwards [he] with ω hω
    simp only [mem_inter_iff,hω]
  rw [hμst,hμs]
  exact (Indep_iff _ _ μ).mp hi u t hu ht

/-- Measurable coordinate variables having adapted almost-sure versions
are exactly strongly adapted to the relative completed filtration. -/
theorem stronglyAdapted_relativeCompleted_of_ae {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Preorder ι] (μ : Measure Ω)
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : ∀ t,Measurable (X t))
    (ha : ∀ t,AEStronglyMeasurable[ℱ t] (X t) μ) :
    StronglyAdapted (relativeCompletedFiltration μ ℱ) X :=
  fun t => (measurable_relativeAeSigma_of_aestronglyMeasurable μ (ℱ t) (X t)
    (hX t) (ha t)).stronglyMeasurable

/-- Relative augmentation by ambient null sets preserves all martingale
identities. It is explicitly constructed; completeness is not imposed as a
new assumption on the initial probability space. -/
theorem martingale_relativeCompleted_of_isFiniteMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : Martingale X ℱ μ) :
    Martingale X (relativeCompletedFiltration μ ℱ) μ := by
  refine ⟨fun t=>(hX.stronglyMeasurable t).mono (le_relativeCompletedFiltration μ ℱ t),?_⟩
  intro s t hst
  apply EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((relativeCompletedFiltration μ ℱ).le s)
    (hX.integrable t) (fun _ _ _=>(hX.integrable s).integrableOn) _
    (((hX.stronglyMeasurable s).mono (le_relativeCompletedFiltration μ ℱ s)).aestronglyMeasurable)
  intro A hA hfin
  obtain ⟨hAm,B,hB,hAB⟩:=hA
  calc
    (∫ω in A,X s ω ∂μ)=(∫ω in B,X s ω ∂μ):=setIntegral_congr_set hAB
    _=(∫ω in B,X t ω ∂μ):=hX.setIntegral_eq hst hB
    _=(∫ω in A,X t ω ∂μ):=setIntegral_congr_set hAB.symm

/-- A continuous adapted version on the relative completion inherits local
martingality using the original localizing sequence. -/
theorem locally_martingale_relativeCompleted_of_indistinguishable {Ω ι : Type*}
    [MeasurableSpace Ω] [LinearOrder ι] [OrderBot ι]
    [TopologicalSpace ι] [MetrizableSpace ι] [SecondCountableTopology ι] [OrderTopology ι]
    [MeasurableSpace ι] [BorelSpace ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X Y : ι → Ω → ℝ) (hX : Locally (fun Z => Martingale Z ℱ μ) ℱ X μ)
    (hYa : StronglyAdapted (relativeCompletedFiltration μ ℱ) Y)
    (hYc : ∀ ω, Continuous (Y · ω)) (heq : ∀ᵐ ω ∂μ, ∀ t, Y t ω = X t ω) :
    Locally (fun Z => Martingale Z (relativeCompletedFiltration μ ℱ) μ)
      (relativeCompletedFiltration μ ℱ) Y μ := by
  have : Nonempty ι := ⟨⊥⟩
  obtain ⟨τ, hτ, hstop⟩ := hX
  let ℱc := relativeCompletedFiltration μ ℱ
  have hτc : IsLocalizingSequence ℱc τ μ := {
    isStoppingTime := fun n t => le_relativeCompletedFiltration μ ℱ t _ (hτ.isStoppingTime n t)
    tendsto_top := hτ.tendsto_top
    mono := hτ.mono }
  refine ⟨τ, hτc, fun n => ?_⟩
  let E : Set Ω := {ω | ((⊥ : ι) : WithTop ι) < τ n ω}
  have hE : MeasurableSet[ℱc ⊥] E := by
    simpa only [E, Set.compl_ofPred, not_le] using (hτc.isStoppingTime n ⊥).compl
  have ha : StronglyAdapted ℱc (fun t => E.indicator (Y t)) :=
    fun t => (hYa t).indicator (ℱc.mono bot_le _ hE)
  have hc (ω : Ω) : Continuous (fun t => E.indicator (Y t) ω) := by
    by_cases hω : ω ∈ E
    · simpa only [Set.indicator_of_mem hω] using hYc ω
    · simpa only [Set.indicator_of_notMem hω] using
        (continuous_const : Continuous (fun _ : ι => (0 : ℝ)))
  refine (martingale_relativeCompleted_of_isFiniteMeasure μ ℱ _ (hstop n)).congr
      (ha.stoppedProcess hc (hτc.isStoppingTime n)) ?_
  intro t
  filter_upwards [heq] with ω hω
  change E.indicator (X (min (t : WithTop ι) (τ n ω)).untopA) ω =
    E.indicator (Y (min (t : WithTop ι) (τ n ω)).untopA) ω
  by_cases hmem : ω ∈ E
  · simpa only [Set.indicator_of_mem hmem] using (hω _).symm
  · simp only [Set.indicator_of_notMem hmem]


end
end LSV
