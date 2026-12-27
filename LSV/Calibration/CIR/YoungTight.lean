/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungGraph

/-!
# Tightness of the calibrated graphs under a first moment alone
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


theorem Step.outside (V : Step D P μ n) (hr : 1 ≤ r) :
    (V.graph : Measure ((ℝ × ℝ) × Sample)).snd {a | a.mean ≤ r}ᶜ ≤
      (ENNReal.ofReal D.T)⁻¹ *
        ENNReal.ofReal (∫ z, largePart r (V.M z) ∂base D P μ) := by
  let A := {z | r < V.M z}
  have ha : MeasurableSet A := measurableSet_lt measurable_const V.M_meas
  have hh : (base D P μ).real A ≤ ∫ z, largePart r (V.M z) ∂base D P μ := by
    have he : (fun z => largePart r (V.M z)) = A.indicator V.M := by
      funext z
      by_cases h : r < V.M z <;> simp [largePart,A,h]
    rw [he,← integral_indicator_one ha]
    refine integral_mono ((integrable_const _).indicator ha) (V.mean_int.indicator ha) ?_
    intro z
    by_cases h : z ∈ A
    · simp only [indicator_of_mem h]
      exact hr.trans (show r < V.M z from h).le
    simp [h]
  have hc := (Sample.sublevel r).measurableSet.compl
  rw [Measure.snd,V.graph_map,Measure.map_apply measurable_snd hc,
    Measure.map_apply V.pair_meas (measurable_snd hc)]
  change ((ENNReal.ofReal D.T)⁻¹ • base D P μ) _ ≤ _
  rw [Measure.smul_apply,smul_eq_mul]
  apply mul_le_mul_right
  refine le_trans (b := base D P μ A) (measure_mono_ae ?_) ?_
  · filter_upwards [V.graph_ae] with z hz h
    change ¬ (V.sample z).mean ≤ r at h
    rw [hz.2] at h
    exact lt_of_not_ge h
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top (base D P μ) _)]
    using ENNReal.ofReal_le_ofReal hh

theorem graph_tight (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    IsTightMeasureSet {m : Measure ((ℝ × ℝ) × Sample) |
      ∃ g ∈ range (fun n => (F n).graph), g.toMeasure = m} := by
  apply IsTightMeasureSet.prodMk
  · apply (isTightMeasureSet_singleton (μ := (weight D P μ : Measure (ℝ × ℝ)))).subset
    rintro m ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
    exact congrArg ProbabilityMeasure.toMeasure (F n).graph_price
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨a,_,ha,ha'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hp := ENNReal.ofReal_pos.mp ha
  have ht := D.pos
  obtain ⟨R,hR,hh⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (Step.mean_tails D P hy hi (show 0 < D.T*a by positivity))).exists
  refine ⟨_,Sample.sublevel R,?_⟩
  rintro m ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
  refine ((F n).outside hR).trans ((mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (hh n (F n))) _).trans ?_)
  rw [ENNReal.ofReal_mul ht.le,← mul_assoc,ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,one_mul]
  exact ha'.le

end FirstMoment

end
end LSV.Calibration.CIR
