/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FirstMarginals

/-!
# Convergence of the whole sequence of factor marginals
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

namespace Narrow
variable {F : ∀ n, Step D P μ n} (L : Narrow F)


theorem projected_limit (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (ht : t ∈ Icc 0 D.T) :
    Tendsto (fun n => ((F n).law t).map Prod.snd) atTop (𝓝 ((L.law t).map Prod.snd)) := by
  have hc := (ProbabilityMeasure.continuous_map (f := @Prod.snd ℝ ℝ) continuous_snd)
  rcases ht.1.eq_or_lt with h|h
  · simp only [← h,Step.law,Sequence.Limit.start,L.start]
    exact hc.continuousAt.tendsto.comp (initial_limit μ)
  have he : ContinuousOn ((D.target P).prices μ) (Icc 0 D.T) :=
    (Classical.choose_spec ((D.target P).coupling μ)).1.continuousOn
  obtain ⟨K,hK,hs,hl⟩ := compact_laws he (firstBudget P μ)
  refine tendsto_of_subseq_tendsto fun σ hσ => ?_
  have hh (n : ℕ) := hs ((F (σ n)).control L.initial_nonnegative hi ht)
  obtain ⟨a,ha,τ,hτ,hu⟩ := hK.tendsto_subseq (x := fun n => (F (σ n)).law t) hh
  have hv := closed_transition (F := F) ⟨h,ht.2⟩ L.initial_nonnegative (hl a ha)
    (hσ.comp hτ.tendsto_atTop) hu
  have hw : (L.law t).map Prod.snd = a.map Prod.snd := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_map]
    exact (L.transition ⟨h,ht.2⟩).marginal_unique hv
  rw [hw]
  exact ⟨τ,hc.continuousAt.tendsto.comp hu⟩

theorem first (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (ht : t ∈ Icc 0 D.T) :
    Integrable Prod.snd (L.law t : Measure (ℝ × ℝ)) ∧
    (∫ z, z.2 ∂(L.law t : Measure (ℝ × ℝ))) =
      P.θ + ((∫ z, z.2 ∂(μ : Measure (ℝ × ℝ)))-P.θ)*P.d t := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,L.start]
    simpa [Parameters.d] using hi
  have hh := (L.transition ⟨h,ht.2⟩).first_exact (Step.marginal_int hi)
  have hm : Measurable (fun y : ℝ => y) := measurable_id
  rw [Step.marginal,Step.marginal,
    integrable_map_measure hm.aestronglyMeasurable measurable_snd.aemeasurable,
    integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hm.aestronglyMeasurable] at hh
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hk := P.hk
  have hs := P.hs
  unfold Parameters.ν Parameters.c HestonPreparation.cirC Parameters.d
  field_simp
  ring


end Narrow

end FirstMoment

end
end LSV.Calibration.CIR
