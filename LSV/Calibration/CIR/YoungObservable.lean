/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.YoungStrong

/-!
# Strong convergence for observables continuous along admissible states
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

open Compensation (Site)
open Rigidity (Admissible)
open Young (R S draw sizeBiased)
open V5 (dx dy)
open LSV.Interval (point Point measurable_point)
open FirstMoment.Projection (v mixed timesId multiplier)


structure Stable (D : Market) (G : Site → Sample → ℝ) : Prop where
  meas : ∀ {k : Site → Sample}, Measurable k → Measurable (fun z => G z (k z))
  bound : ∃ C : ℝ, ∀ z : Site, z.1 ∈ Ioc 0 D.T → ∀ a, ‖G z a‖ ≤ C
  limit : ∀ (z : Site) {a : Sample} {u : ℕ → Sample}, Admissible a.state →
    (∀ n, Admissible (u n).state) → Tendsto u atTop (𝓝 a) →
      Tendsto (fun n => G z (u n)) atTop (𝓝 (G z a))

namespace Stable
variable {G H : Site → Sample → ℝ}

theorem integrable (hG : Stable D G) {k : Site → Sample} (hk : Measurable k) :
    Integrable (fun z => G z (k z)) (base D P μ) := by
  obtain ⟨K,hK⟩ := hG.bound
  exact Integrable.of_bound (hG.meas hk).aestronglyMeasurable K
    (Step.dates.mono (fun z hz => hK z hz _))

theorem add (hG : Stable D G) (hH : Stable D H) :
    Stable D (fun z a => G z a + H z a) := by
  obtain ⟨A,hA⟩ := hG.bound
  obtain ⟨B,hB⟩ := hH.bound
  exact ⟨fun hk => (hG.meas hk).add (hH.meas hk),⟨A+B,fun z hz _ =>
    (norm_add_le ..).trans (add_le_add (hA z hz _) (hB z hz _))⟩,fun z _ _ ha hu ht =>
      (hG.limit z ha hu ht).add (hH.limit z ha hu ht)⟩

theorem mul {w : Site → ℝ} (hG : Stable D G) (hm : Measurable w)
    (hw : ∀ z : Site, z.1 ∈ Icc 0 D.T → ‖w z‖ ≤ C) :
    Stable D (fun z a => w z * G z a) := by
  obtain ⟨A,hA⟩ := hG.bound
  refine ⟨fun hk => hm.mul (hG.meas hk),⟨C*A,fun z hz a => ?_⟩,
    fun z _ _ ha hu ht => (hG.limit z ha hu ht).const_mul _⟩
  rw [norm_mul]
  have hc := hw z (Ioc_subset_Icc_self hz)
  exact mul_le_mul hc (hA z hz a) (norm_nonneg _) ((norm_nonneg _).trans hc)

end Stable

namespace Young
variable {F : ∀ n, Step D P μ n} (L : Young F)
  (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) {G : Site → Sample → ℝ}

theorem strong_observable (hG : Stable D G) :
    Tendsto (fun n => ∫ z, ‖G z (L.observation n z) - G z (L.point hi z)‖ ∂base D P μ)
      atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := hG.bound
  refine tendsto_of_subseq_tendsto fun σ hσ => ?_
  obtain ⟨τ,_,ht⟩ := L.subsequence hi hσ
  refine ⟨τ,?_⟩
  have he : (0:ℝ) = ∫ _ : Site, (0:ℝ) ∂base D P μ := by simp
  rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => K+K)
    (fun n => ((hG.meas (F (L.σ (σ (τ n)))).sample_meas).sub
      (hG.meas (L.point_meas hi))).norm.aestronglyMeasurable)
    (integrable_const _) (fun n => ?_) ?_
  · filter_upwards [Step.dates] with z hz
    rw [norm_norm]
    exact (norm_sub_le ..).trans (add_le_add (hK z hz _) (hK z hz _))
  filter_upwards [ht] with z hz
  have hh := hG.limit z (L.point_valid hi z) (fun n => (F (L.σ (σ (τ n)))).admissible z) hz
  simpa only [sub_self,norm_zero] using! (hh.sub_const (G z (L.point hi z))).norm

theorem set_observable (hG : Stable D G) (E : Set Site) :
    Tendsto (fun n => ∫ z in E, G z (L.observation n z) ∂base D P μ) atTop
      (𝓝 (∫ z in E, G z (L.point hi z) ∂base D P μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(L.strong_observable hi hG).eventually (gt_mem_nhds hε)] with n hn
  have h₀ := hG.integrable (P := P) (μ := μ) (F (L.σ n)).sample_meas
  have h₁ := hG.integrable (P := P) (μ := μ) (L.point_meas hi)
  rw [dist_eq_norm,← integral_sub h₀.integrableOn h₁.integrableOn]
  exact ((norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral (h₀.sub h₁).norm (ae_of_all _ fun _ => norm_nonneg _))).trans_lt hn

end Young

end FirstMoment

end
end LSV.Calibration.CIR
