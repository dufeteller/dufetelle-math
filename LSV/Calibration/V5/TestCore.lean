/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import LSV.Calibration.V5.Generator
import LSV.SpatialSmoothTestSeparation

/-!
# One countable family for moment compactness and the full plane equation
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
open LSV.Interval (Point SectionDerivative)
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV.Calibration.V5
noncomputable section

variable {d : Data} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]


namespace Tests
def component (f : smoothCompactTests) : Fin 6 → smoothCompactTests :=
  ![f,dx f,dy f,dx (dx f),dy (dx f),dy (dy f)]

def jet (f : smoothCompactTests) (i : Fin 6) : C(ℝ × ℝ,ℝ) × ℝ :=
  (⟨(component f i),(component f i).property.1.continuous⟩, ‖boundedTest (component f i)‖)

def value (f : smoothCompactTests) (ν : ProbabilityMeasure (ℝ × ℝ)) :=
  ∫ z, f z ∂(ν : Measure (ℝ × ℝ))

theorem continuous_value (f : smoothCompactTests) : Continuous (value f) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction (boundedTest f)

def Core (φ : ℕ → smoothCompactTests) : Prop :=
  ∀ f : smoothCompactTests, ∃ r : ℕ → ℕ,
    Tendsto (fun n => jet (φ (r n))) atTop (𝓝 (jet f))

theorem exists_core : ∃ φ : ℕ → smoothCompactTests, Core φ := by
  let f₀ : smoothCompactTests := 0
  let J := range jet
  have : Nonempty J := ⟨⟨jet f₀, f₀,rfl⟩⟩
  obtain ⟨v,hv⟩ := TopologicalSpace.exists_dense_seq J
  choose φ hφ using fun n => (v n).property
  refine ⟨φ, fun f => ?_⟩
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (hv ⟨jet f,f,rfl⟩)
  choose r hr using hu
  refine ⟨r,(tendsto_subtype_rng.mp hl).congr' (Eventually.of_forall fun n => ?_)⟩
  exact ((hφ (r n)).trans (congrArg Subtype.val (hr n))).symm

variable {f : smoothCompactTests} {g : ℕ → smoothCompactTests}
  (h : Tendsto (fun n => jet (g n)) atTop (𝓝 (jet f)))

include h in
theorem component_tends (i : Fin 6) (z : ℝ × ℝ) :
    Tendsto (fun n => (component (g n) i) z) atTop (𝓝 ((component f i) z)) := by
  have hc : Continuous (fun u : C(ℝ × ℝ,ℝ) => u z) := continuous_eval_const z
  exact (hc.tendsto _).comp ((continuous_fst.tendsto _).comp (tendsto_pi_nhds.mp h i))

include h in
theorem component_bound (i : Fin 6) :
    ∃ C : ℝ, ∀ n z, ‖(component (g n) i) z‖ ≤ C := by
  obtain ⟨C,hC⟩ := ((continuous_snd.tendsto _).comp (tendsto_pi_nhds.mp h i)).bddAbove_range
  exact ⟨C, fun n z => ((boundedTest (component (g n) i)).norm_coe_le_norm z).trans (hC ⟨n,rfl⟩)⟩

include h in
theorem value_tends (ν : ProbabilityMeasure (ℝ × ℝ)) :
    Tendsto (fun n => value (g n) ν) atTop (𝓝 ((value f) ν)) := by
  obtain ⟨C,hC⟩ := component_bound h 0
  exact tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (g n).property.1.continuous.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hC n)) (ae_of_all _ (component_tends h 0))


variable {φ : ℕ → smoothCompactTests}

theorem Core.separates (hφ : Core φ) {μ ν : ProbabilityMeasure (ℝ × ℝ)}
    (he : ∀ k, value (φ k) μ = value (φ k) ν) : μ = ν := by
  apply spatial_probability_eq_of_smooth_compact_moments
  intro f
  let ψ : smoothCompactTests := ⟨f.1,f.2⟩
  obtain ⟨r,hr⟩ := hφ ψ
  exact tendsto_nhds_unique ((value_tends hr μ).congr'
    (Eventually.of_forall fun n => he (r n))) (value_tends hr ν)

theorem Core.converges (hφ : Core φ)
    {K : Set (ProbabilityMeasure (ℝ × ℝ))} (hK : IsCompact K)
    {u : ℕ → ProbabilityMeasure (ℝ × ℝ)}
    (hu : ∀ n, u n ∈ K) (h : ∀ i, CauchySeq (fun n => value (φ i) (u n))) :
    ∃ ν ∈ K, Tendsto u atTop (𝓝 ν) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G (ν : K) (i : ℕ) := value (φ i) ν.val
  have hG : Continuous G :=
    continuous_pi fun i => (continuous_value (φ i)).comp continuous_subtype_val
  have he := hG.isClosedEmbedding (fun u v huv => Subtype.ext (hφ.separates
     (congrFun huv)))
  let v (n : ℕ) : K := ⟨u n,hu n⟩
  choose F hF using fun i => cauchySeq_tendsto_of_complete (h i)
  have hv : Tendsto (G ∘ v) atTop (𝓝 F) := tendsto_pi_nhds.mpr hF
  obtain ⟨ν,hν⟩ := he.isClosed_range.mem_of_tendsto hv
    (Eventually.of_forall fun n => mem_range_self (v n))
  rw [← hν] at hv
  exact ⟨ν.val,ν.property,continuous_subtype_val.continuousAt.tendsto.comp
    (he.tendsto_nhds_iff.mpr hv)⟩

end Tests
end
end LSV.Calibration.V5
