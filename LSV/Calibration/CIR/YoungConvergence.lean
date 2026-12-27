/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungDistance

/-!
# Convergence of the conditional law and mean pair in measure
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

open ProbabilityTheory
open LSV.Interval (Cylinder Model cylinderPoint measurable_cylinderPoint)

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)

variable {g : Sample → ℝ} {w : ℝ × ℝ → ℝ}

open FirstMoment.Projection (timesId timesId_regular multiplier mixed)
variable {f : ℝ → ℝ}

open Tensor (Regular)
open Compensation (Site times past)
open FirstMoment.Projection (v reaction reaction_regular)
variable {u : ℝ → ℝ} {a : ℝ}

variable (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ)))

local instance : MetricSpace Sample := TopologicalSpace.metrizableSpaceMetric _


theorem approximate_point :
    ∀ ε > (0:ℝ), ∃ s : SimpleFunc Site Sample,
      (∫ z, boundedDist (L.point hi z) (s z) ∂base D P μ) < ε := by
  let h := (L.point_meas hi).stronglyMeasurable
  have he : Tendsto (fun n => ∫ z, boundedDist (L.point hi z) (h.approx n z) ∂base D P μ)
      atTop (𝓝 (∫ _ : Site, (0:ℝ) ∂base D P μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (boundedDist_int (β := base D P μ) (L.point_meas hi)
        (h.approx n).measurable).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun _ => boundedDist_bound _ _) ?_
    refine ae_of_all _ fun z => ?_
    simpa only [boundedDist,dist_self,min_eq_right zero_le_one] using!
      (tendsto_const_nhds (x := (1:ℝ))).min
        ((tendsto_const_nhds (x := L.point hi z)).dist (h.tendsto_approx z))
  rw [integral_const,smul_zero] at he
  intro ε hε
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hε)).exists
  exact ⟨h.approx n,hn⟩

theorem distance_limit :
    Tendsto (fun n => ∫ z, boundedDist (L.observation n z) (L.point hi z) ∂base D P μ)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s,hs⟩ := L.approximate_point hi (ε/2) (by positivity)
  filter_upwards [(L.simple_distance hi s).eventually (gt_mem_nhds hs)] with n hn
  have hn' : (∫ z, boundedDist (L.observation n z) (s z) ∂base D P μ) < ε/2 := hn
  have hm := (F (L.σ n)).sample_meas
  have h₀ := boundedDist_int (β := base D P μ) hm s.measurable
  have h₁ := boundedDist_int (β := base D P μ) (L.point_meas hi) s.measurable
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => boundedDist_nonneg _ _))]
  refine lt_of_le_of_lt ?_ (show _ < ε by simpa using add_lt_add hn' hs)
  rw [← integral_add h₀ h₁]
  refine integral_mono (boundedDist_int hm (L.point_meas hi)) (h₀.add h₁) fun z => ?_
  exact (boundedDist_triangle _ (s z) _).trans_eq (congrArg (_ + ·)
    (show boundedDist (s z) (L.point hi z) = boundedDist (L.point hi z) (s z) by
      rw [boundedDist,boundedDist,dist_comm]))

theorem in_measure : TendstoInMeasure (base D P μ) L.observation atTop (L.point hi) := by
  refine tendstoInMeasure_iff_dist.mpr fun ε hε => ?_
  let e := min 1 ε
  have hp : 0 < e := lt_min one_pos hε
  have ht := ENNReal.tendsto_ofReal ((L.distance_limit hi).div_const e)
  rw [zero_div,ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) fun n => ?_
  let d := fun z => boundedDist (L.observation n z) (L.point hi z)
  have hg : Integrable d (base D P μ) :=
    boundedDist_int (F (L.σ n)).sample_meas (L.point_meas hi)
  have hb := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ =>
    boundedDist_nonneg _ _) hg e
  have he := ENNReal.ofReal_le_ofReal ((le_div_iff₀' hp).mpr hb)
  rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  refine le_trans (measure_mono ?_) he
  exact fun z hz => min_le_min (le_refl (1:ℝ)) hz

theorem subsequence {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ᵐ z ∂base D P μ,
      Tendsto (fun i => L.observation (σ (τ i)) z) atTop (𝓝 (L.point hi z)) :=
  ((L.in_measure hi).comp hσ).exists_seq_tendsto_ae

end Young

end FirstMoment

end
end LSV.Calibration.CIR
