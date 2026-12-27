/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.CommonDates
import LSV.Calibration.CIR.MovingCriterion

/-!
# Bounded temporal derivative implies the time-score condition
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field Bdd)
open scoped ContDiff
namespace Fisher
variable {T ε κ : ℝ}

open ProbabilityTheory
open V5 (averageLaw)
open LSV.Interval (PriceDensity SectionDerivative)
variable {d : V5.Data} {Q : ℝ → ProbabilityMeasure ℝ} {k : ℝ → ℝ} {f g : Field}

variable {δ : ℝ}

variable (H : V5.Target d) (q : PriceDensity d.T Q) (hQ : V5.PriceEquation d.a d.T Q)


variable {L : ℝ≥0}

theorem lip_space (hf : LipschitzWith L f) (t : ℝ) :
    LipschitzWith L (fun x => f (t,x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using hf.dist_le_mul (t,x) (t,y)

theorem lip_swap (hf : LipschitzWith L f) : LipschitzWith L (fun z : ℝ × ℝ => f z.swap) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Prod.dist_eq,Prod.fst_swap,Prod.snd_swap,max_comm] using hf.dist_le_mul x.swap y.swap

def secondSlope (f : Field) : Field := fun z => deriv (fun v => f (z.1,v)) z.2

theorem slope_bdd (hf : LipschitzWith L f) : Bdd (secondSlope f) :=
  ⟨measurable_deriv_with_param (f := fun t x => f (t,x)) hf.continuous,
    L,L.coe_nonneg,fun _ => norm_deriv_le_of_lipschitz (lip_space hf _)⟩

theorem of_lip (hf : LipschitzWith L f) (hb : Bdd f) (hn : ∀ z, 0 ≤ f z)
    (he : ∀ᵐ t ∂times d.T, ∀ x, f (t,x) = d.a (t,x)) : Nonempty (Transport d) := by
  let v : Field := fun z => f z.swap
  have hv : LipschitzWith L v := lip_swap hf
  refine ⟨⟨f,fun z => secondSlope v z.swap,secondSlope f,
    ⟨hb,hn,fun t _ => (lip_space hf t).continuous⟩,(slope_bdd hv).comp measurable_swap,
    slope_bdd hf,fun x => ?_,?_,fun t _ => (lip_space hf t).continuous,he⟩⟩
  · have hl := lip_space hv x
    exact ⟨hl.lipschitzOnWith.absolutelyContinuousOnInterval,
      ae_restrict_of_ae (hl.ae_differentiableAt_real.mono fun _ h => h.hasDerivAt)⟩
  filter_upwards with t
  have hl := lip_space hf t
  refine ⟨_,EventuallyEq.rfl,fun _ _ _ _ => hl.lipschitzOnWith.absolutelyContinuousOnInterval,?_⟩
  rw [Measure.restrict_univ]
  exact hl.ae_differentiableAt_real.mono fun _ h => h.hasDerivAt

include H in
theorem transport (ht : Temporal d.T d.a) : Nonempty (Transport d) := by
  obtain ⟨L,f,hl,he⟩ := common_dates H ht
  have hu := H.bounds 0 ⟨le_rfl,d.T_pos.le⟩ 0
  have hh := hu.1.trans hu.2
  have hv := (hl.min_const H.amax).const_max H.amin
  have hn (z) := H.amin_pos.le.trans (le_max_left H.amin (min (f z) H.amax))
  refine of_lip hv ⟨hv.continuous.measurable,H.amax,H.amin_pos.le.trans hh,fun z => ?_⟩ hn ?_
  · rw [abs_of_nonneg (hn z)]
    exact max_le hh (min_le_right ..)
  filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with t hs hm
  intro x
  have hb := H.bounds t (Ioc_subset_Icc_self hm) x
  rw [hs,min_eq_left hb.2,max_eq_right hb.1]

include H q hQ in
theorem temporal_score (ht : Temporal d.T d.a) : ∃ β : Field, Score.TimeScore d.T Q β := by
  obtain ⟨A⟩ := transport H ht
  exact A.score H q hQ

include H q hQ in
theorem lemma_three (h : Temporal d.T d.a ∨ SpatialSecond d.T d.a) :
    ∃ β : Field, Score.TimeScore d.T Q β :=
  h.elim (temporal_score H q hQ) (spatial_score H q hQ)

end Fisher

end
end LSV.Calibration.CIR
