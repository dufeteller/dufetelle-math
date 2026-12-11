import Foundations.Probability.RelativeCompletion
import DufetelleMath.Probability.ProgressivePrimitiveProduct

/-! Regular path versions on the relative completion of an existing filtration. -/

open MeasureTheory Set Filter
open LSV (relativeCompletedFiltration le_relativeCompletedFiltration)

namespace DufetelleMath.Probability

/-- On the relative completion, an almost-sure path property holds everywhere
after replacing the exceptional paths by a deterministic path with that property. -/
theorem exists_adapted_version_of_ae_path_property
    {Ω ι E : Type*} [MeasurableSpace Ω] [Preorder ι] [TopologicalSpace E]
    (μ : Measure Ω) (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    {X : ι → Ω → E} (hX : StronglyAdapted ℱ X) (P : (ι → E) → Prop)
    (hP : ∀ᵐ u ∂μ, P (X · u)) {fallback : ι → E} (hf : P fallback) :
    ∃ Y : ι → Ω → E, StronglyAdapted (relativeCompletedFiltration μ ℱ) Y ∧
      (∀ u, P (Y · u)) ∧ ∀ᵐ u ∂μ, ∀ t, Y t u = X t u := by
  classical
  obtain ⟨G, hGae, hGm, hGsub⟩ := Filter.IsMeasurablyGenerated.exists_measurable_subset hP
  let Y := fun t u => if u ∈ G then X t u else fallback t
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro t
    have hg : MeasurableSet[relativeCompletedFiltration μ ℱ t] G := by
      refine ⟨hGm, univ, MeasurableSet.univ, ?_⟩
      filter_upwards [hGae] with u hu
      simp only [hu, mem_univ]
    exact ((hX t).mono (le_relativeCompletedFiltration μ ℱ t)).ite hg stronglyMeasurable_const
  · intro u
    by_cases hu : u ∈ G
    · simpa only [Y, ite_eq_left hu] using (show P (X · u) from hGsub hu)
    · simpa only [Y, ite_eq_right hu] using hf
  · filter_upwards [hGae] with u hu t
    exact ite_eq_left hu

/-- The time primitive is monotone if the path is nonnegative almost everywhere on the horizon. -/
theorem progressivePrimitive_monotone {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} (U : Icc a b → Ω → ℝ) (u : Ω)
    (hi : IntegrableOn (fun s => progressiveRealExtension hab U s u) (Ioc a b))
    (hU : ∀ᵐ s ∂volume.restrict (Ioc a b), 0 ≤ progressiveRealExtension hab U s u) :
    Monotone (fun t => progressivePrimitive hab U t u) := by
  intro s t hst
  have hs : Ioc a t.1 ⊆ Ioc a b := Ioc_subset_Ioc le_rfl t.2.2
  apply setIntegral_mono_set (hi.mono_set hs)
    (ae_mono (Measure.restrict_mono hs le_rfl) hU)
  exact ae_of_all _ (Ioc_subset_Ioc le_rfl hst)

/-- Almost-sure pathwise time integrability gives a continuous version everywhere.
For a nonnegative integrand the same version is increasing. -/
theorem exists_regular_progressive_primitive
    {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
    (U : Icc a b → Ω → ℝ) (hU : IsStronglyProgressive ℱ U)
    (hi : ∀ᵐ u ∂μ, IntegrableOn (fun s => progressiveRealExtension hab U s u) (Ioc a b)) :
    ∃ A : Icc a b → Ω → ℝ,
      StronglyAdapted (relativeCompletedFiltration μ ℱ) A ∧
      (∀ u, Continuous (A · u)) ∧ (∀ u, A ⟨a, le_rfl, hab⟩ u = 0) ∧
      ((∀ t u, 0 ≤ U t u) → ∀ u, Monotone (A · u)) ∧
      (∀ᵐ u ∂μ, ∀ t, A t u = progressivePrimitive hab U t u) := by
  let P := fun path : Icc a b → ℝ =>
    Continuous path ∧ path ⟨a, le_rfl, hab⟩ = 0 ∧ ((∀ t u, 0 ≤ U t u) → Monotone path)
  have hp : ∀ᵐ u ∂μ, P (fun t => progressivePrimitive hab U t u) := by
    filter_upwards [hi] with u hu
    refine ⟨progressivePrimitive_continuous hab U u hu, by simp [progressivePrimitive], ?_⟩
    intro hn
    exact progressivePrimitive_monotone hab U u hu (ae_of_all _ fun s => hn _ u)
  have hzero : P (fun _ => 0) := ⟨continuous_const, rfl, fun _ => monotone_const⟩
  obtain ⟨A, hA, hpath, heq⟩ := exists_adapted_version_of_ae_path_property μ ℱ
    (progressivePrimitive_adapted hab ℱ U hU) P hp hzero
  exact ⟨A, hA, fun u => (hpath u).1, fun u => (hpath u).2.1, fun hn u => (hpath u).2.2 hn, heq⟩

/-- The energy primitive is the time integral of the square of a process. -/
noncomputable def progressiveEnergy {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} (U : Icc a b → Ω → ℝ) (t : Icc a b) (u : Ω) : ℝ :=
  progressivePrimitive hab (fun t u => U t u ^ 2) t u

theorem progressiveEnergy_adapted {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} [MeasurableSpace Ω]
    (ℱ : Filtration (Icc a b) (inferInstance : MeasurableSpace Ω))
    (U : Icc a b → Ω → ℝ) (hU : IsStronglyProgressive ℱ U) :
    StronglyAdapted ℱ (progressiveEnergy hab U) := by
  apply progressivePrimitive_adapted hab ℱ
  intro t
  exact (hU t).pow 2

theorem progressiveEnergy_continuous_monotone {a b : ℝ} (hab : a ≤ b)
    {Ω : Type*} (U : Icc a b → Ω → ℝ) (u : Ω)
    (hi : IntegrableOn (fun s => (progressiveRealExtension hab U s u) ^ 2) (Ioc a b)) :
    Continuous (fun t => progressiveEnergy hab U t u) ∧ Monotone (fun t => progressiveEnergy hab U t u) :=
  ⟨progressivePrimitive_continuous hab (fun t u => U t u ^ 2) u hi,
    progressivePrimitive_monotone hab (fun t u => U t u ^ 2) u hi (ae_of_all _ fun _ => sq_nonneg _)⟩

end DufetelleMath.Probability
