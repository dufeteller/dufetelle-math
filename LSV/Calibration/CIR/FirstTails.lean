/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FirstStep

/-!
# Estimate (37) uniformly in the initial truncation and the date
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

namespace Step
variable (V : Step D P μ n)


abbrev marginal (μ : ProbabilityMeasure (ℝ × ℝ)) := (μ : Measure (ℝ × ℝ)).map Prod.snd

theorem marginal_nonneg (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2) :
    ∀ᵐ y ∂marginal μ, 0 ≤ y :=
  (ae_map_iff measurable_snd.aemeasurable (by measurability)).mpr hy

theorem marginal_int (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) :
    Integrable (fun y => y) (marginal μ) :=
  (integrable_map_measure (by fun_prop) measurable_snd.aemeasurable).mpr hi

theorem start_rem (n : ℕ) (P : Parameters) (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (hc : 0 < C) (hs : 0 < s) :
    (∫ y, remainder P.ν C s y ∂startFactor μ n) ≤
      ∫ y, remainder P.ν C s y ∂marginal μ := by
  have he := Transition.rem_int P.positive hc hs (start_nonneg n hy) (start_int n hy)
  have hh := Transition.rem_int P.positive hc hs (marginal_nonneg hy) (marginal_int hi)
  have ha : Measurable (remainder P.ν C s) := by unfold remainder; fun_prop
  have hm : Measurable (fun z : ℝ × ℝ => min z.2 (n:ℝ)) := by fun_prop
  rw [start_map,integrable_map_measure ha.aestronglyMeasurable hm.aemeasurable] at he
  rw [marginal,integrable_map_measure ha.aestronglyMeasurable measurable_snd.aemeasurable] at hh
  rw [start_map,marginal,integral_map hm.aemeasurable ha.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable ha.aestronglyMeasurable]
  exact integral_mono_ae he hh (hy.mono fun _ hz =>
    Transition.rem_mono P.positive hc hs (le_min hz (by positivity)) le_rfl (min_le_left ..))

theorem uniform_tail (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) (ht : t ∈ Icc 0 D.T)
    (hs : 0 < s) (hr : 2/s ≤ r) :
    (∫ y, largePart r y ∂V.factor t) ≤ 2*∫ y, remainder P.ν (scale P) s y ∂marginal μ := by
  have hc : 0 < scale P := div_pos (sq_pos_of_pos P.hs) (mul_pos two_pos P.hk)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (start_rem n P hy hi hc hs) two_pos.le)
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,factor,law,V.h.start,← integral_const_mul]
    have hn := start_nonneg n hy
    exact integral_mono_ae (Transition.largePart_int r (start_int n hy))
      ((Transition.rem_int P.positive hc hs hn (start_int n hy)).const_mul 2)
      (hn.mono fun _ hz => Transition.largePart_start P.positive hc hs hz hr)
  exact (V.transition ⟨h,ht.2⟩).largePart_bound (scales P ht.1).1 (scales P ht.1).2
    hs (start_int n hy) hr

theorem estimate_thirty_seven (D : Market) (P : Parameters)
    (hy : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 ≤ z.2)
    (hi : Integrable Prod.snd (μ : Measure (ℝ × ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ n, ∀ V : Step D P μ n, ∀ t ∈ Icc 0 D.T,
      (∫ y, largePart r y ∂V.factor t) < ε := by
  have hc : 0 < scale P := div_pos (sq_pos_of_pos P.hs) (mul_pos two_pos P.hk)
  have he := (Transition.rem_limit P.positive hc (marginal_nonneg hy) (marginal_int hi)).const_mul 2
  rw [mul_zero] at he
  obtain ⟨s,hs,h⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (he.eventually (gt_mem_nhds hε))).exists
  filter_upwards [eventually_ge_atTop (2/s)] with r hr
  exact fun _ V _ ht => (V.uniform_tail hy hi ht hs hr).trans_lt h


end Step

end FirstMoment

end
end LSV.Calibration.CIR
