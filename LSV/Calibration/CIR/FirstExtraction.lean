/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FirstCompact
import LSV.Calibration.CIR.FamilyExtraction

/-!
# Narrow convergence for the initial truncations at all dates
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

namespace FirstMoment
open Transition (largePart remainder)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {b C s t r : ℝ} {n : ℕ}

open LSV.Interval.Clock (Paths)
open Sequence.Limit.WeakSolution (scale scales firstBudget)

variable (F : ∀ n, Step D P μ n)


theorem Step.control (V : Step D P μ n) (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (ht : t ∈ Icc 0 D.T) :
    V.law t ∈ controlled D.T ((D.target P).prices μ) (firstBudget P μ) := by
  have hj : Integrable Prod.snd (initial μ n : Measure (ℝ × ℝ)) := by
    simpa using initial_high n hy (b := 1) zero_le_one
  obtain ⟨hl,hb⟩ := V.solution.linear_moment V.core hj ht
  have hl' := (V.solution.exact_first V.core hj ht).1
  refine ⟨V.h.lives t,t,ht,V.common_price ht,hl',?_⟩
  refine (integral_mono hl' hl (fun z => le_abs_self _)).trans (hb.trans ?_)
  unfold firstBudget
  rw [initial_map,integral_map (cap_meas n).aemeasurable measurable_snd.aestronglyMeasurable]
  rw [initial_map,integrable_map_measure measurable_snd.aestronglyMeasurable
    (cap_meas n).aemeasurable] at hj
  exact add_le_add le_rfl (integral_mono hj hi (fun z => min_le_left ..))

open V5.Tests (value)
theorem time_control (f : smoothCompactTests) (n : ℕ) {s t : ℝ}
    (hs : s ∈ Icc 0 D.T) (ht : t ∈ Icc 0 D.T) :
    |value f ((F n).law t)-value f ((F n).law s)| ≤ |Stage.envelope P D f| * dist t s := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)
  rw [← Real.dist_eq]
  rcases le_total s t with h|h
  · rw [Real.dist_eq t s,abs_of_nonneg (sub_nonneg.mpr h)]
    exact (F n).h.observable_bound (F n).core f hs.1 h ht.2
  rw [dist_comm,dist_comm t s,Real.dist_eq s t,abs_of_nonneg (sub_nonneg.mpr h)]
  exact (F n).h.observable_bound (F n).core f ht.1 h hs.2

structure Narrow where
  σ : ℕ → ℕ
  strict : StrictMono σ
  law : ℝ → ProbabilityMeasure (ℝ × ℝ)
  continuous : Continuous law
  start : law 0 = μ
  lives : ∀ t, ∀ᵐ z ∂(law t : Measure (ℝ × ℝ)), 0 ≤ z.2
  narrow : ∀ t ∈ Icc 0 D.T, Tendsto (fun n => (F (σ n)).law t) atTop (𝓝 (law t))

theorem extract (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) : Nonempty (Narrow F) := by
  let : MetricSpace (ProbabilityMeasure (ℝ × ℝ)) := TopologicalSpace.metrizableSpaceMetric _
  have hc : ContinuousOn ((D.target P).prices μ) (Icc 0 D.T) :=
    (Classical.choose_spec ((D.target P).coupling μ)).1.continuousOn
  obtain ⟨K,hK,hs,hl⟩ := compact_laws hc (firstBudget P μ)
  have hh (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 D.T) := hs ((F n).control hy hi ht)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν : ℕ → Icc (0:ℝ) D.T → K := fun n t => ⟨(F n).law t,hh n t t.property⟩
  obtain ⟨φ,hφ⟩ := V5.Tests.exists_core
  let G (u : K) (i : ℕ) := value (φ i) u.val
  have hc : Continuous G :=
    continuous_pi fun i => (V5.Tests.continuous_value (φ i)).comp continuous_subtype_val
  have hg : Function.Injective G := fun _ _ h => Subtype.ext (hφ.separates (congrFun h))
  obtain ⟨u,σ,hσ,hu⟩ := asymptotic_arzela_ascoli ν
    (compact_asymptotic_modulus_of_separating_tests G hc hg ν fun i =>
      ⟨_,abs_nonneg (Stage.envelope P D (φ i)),0,fun n _ t s =>
        time_control F (φ i) n s.property t.property⟩)
  let v (t : ℝ) := (u (scalarTimeClamp D.T D.pos.le t)).val
  have he (t : ℝ) (ht : t ∈ Icc 0 D.T) : v t = (u ⟨t,ht⟩).val := by
    have hh : scalarTimeClamp D.T D.pos.le t = (⟨t,ht⟩ : Icc (0:ℝ) D.T) :=
      Subtype.ext (scalarTimeClamp_value _ _ _ ht)
    unfold v
    rw [hh]
  have hv (t : ℝ) (ht : t ∈ Icc 0 D.T) :
      Tendsto (fun n => (F (σ n)).law t) atTop (𝓝 (v t)) := by
    rw [he t ht]
    exact continuous_subtype_val.continuousAt.tendsto.comp (hu.tendsto_at ⟨t,ht⟩)
  refine ⟨σ,hσ,v,?_,?_,fun t => hl _ (u _).property,hv⟩
  · exact continuous_subtype_val.comp (u.continuous.comp (scalarTimeClamp D.T D.pos.le).continuous)
  have h₀ := hv 0 ⟨le_rfl,D.pos.le⟩
  simp only [Step.law,Sequence.Limit.start] at h₀
  exact tendsto_nhds_unique h₀ ((initial_limit μ).comp hσ.tendsto_atTop)

end FirstMoment

end
end LSV.Calibration.CIR
