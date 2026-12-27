/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.TranslationBudget
import LSV.Calibration.CIR.TranslationTail

/-!
# The space-time translation estimate before removing the initial strip
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open CIR.Dynamic (Budget)
open Sequence.Limit (WeakSolution)
open LSV.Interval (Cylinder Model)
namespace Quadratic.Construction
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {reg : Regime} (U : Construction D P μ m reg) {z : ℝ × ℝ} {K p : ℝ}

open LSV.Interval (SectionDerivative)
open Sequence.Limit (expense)

variable {v : ℝ × ℝ} {r s d t x u B : ℝ} {S : Strip D}

variable {R : ℝ}

variable {η : ℝ}


theorem gap_clock (v : ℝ × ℝ) : Integrable (U.gap v) (D.model P).clock := by
  have hm : Measurable (U.gap v) := U.gap_measurable.comp
    (measurable_const.prodMk measurable_id)
  apply Integrable.of_bound hm.aestronglyMeasurable 2
  filter_upwards [U.good_times] with t ht
  have hb := U.gap_bounds v ht
  exact (Real.norm_of_nonneg hb.1).trans_le hb.2

theorem gap_strip (hR : R+2+1 ≤ S.K) (hp : 0 < R) (hr : 0 < r) (hs : 0 < s) (hB : 0 < B)
    (hb : ∀ z ∈ S.box, U.F.q.q z ≤ B)
    (hi : Budget S.area (U.translationWeight r s) K)
    (hc : Integrable U.variationCost S.area) (hd : Admissible r s v)
    (hη : 0 < η) (htail : ∀ t ∈ Icc 0 D.T,
      (U.F.Z.Q t : Measure ℝ) (Icc (-R) R)ᶜ ≤ ENNReal.ofReal η) :
    Budget S.time (U.gap v) (3*B*(2+2*(R+2))*K+D.T*(η+η)) := by
  have ht : S.time ≤ (D.model P).clock :=
    Measure.restrict_mono (Icc_subset_Icc S.start.le le_rfl) le_rfl
  have hh : Budget S.time (U.lineWeight S r s) K :=
    ⟨hi.integrable.integral_prod_left,(integral_prod _ hi.integrable).symm.le.trans hi.upper⟩
  have hj : Budget S.time (fun _ => η+η) (D.T*(η+η)) := by
    refine ⟨integrable_const _,?_⟩
    rw [Strip.time,setIntegral_const,Real.volume_real_Icc_of_le S.before.le,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ S.start.le) (by positivity)
  have he := (hh.scale (by positivity : 0 ≤ 3*B*(2+2*(R+2)))).add hj
  have hg := (U.gap_clock v).mono_measure ht
  refine ⟨hg,(integral_mono_ae hg he.integrable ?_).trans he.upper⟩
  filter_upwards [ae_mono ht U.good_times,ae_restrict_mem measurableSet_Icc,
    hi.integrable.prod_right_ae,U.rows hR hr hs hB hb hi.integrable hc hd] with t hg' ht' hw hy
  have hb' := U.row_budget hR (by positivity) hB hd ht' hs hw
  obtain ⟨hu,hu'⟩ := U.row_integral hg' v
  rw [hu',← integral_add_compl (measurableSet_Ioc (a := -(R+2)) (b := R+2)) hu]
  exact add_le_add ((integral_mono_ae hu.integrableOn hb'.integrable hy).trans hb'.upper)
    (U.row_tail hg' hd.step hη (htail _ ⟨hg'.date.1.le,hg'.date.2⟩))

theorem gap_full (S : Strip D) (v : ℝ × ℝ) :
    (∫ t, U.gap v t ∂(D.model P).clock) ≤ 2*S.δ + ∫ t, U.gap v t ∂S.time := by
  let early := (Icc 0 S.δ).indicator (fun _ => (2:ℝ))
  have hi' : Integrable early (D.model P).clock := (integrable_const _).indicator measurableSet_Icc
  have he : (∫ t, early t ∂(D.model P).clock) ≤ 2*S.δ := by
    unfold early
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hle : (D.model P).clock (Icc 0 S.δ) ≤ volume (Icc 0 S.δ) := Measure.restrict_le_self _
    exact (show (D.model P).clock.real (Icc 0 S.δ) ≤ volume.real (Icc 0 S.δ) from
      ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne hle).trans_eq
        (by rw [volume_real_Icc,sub_zero,max_eq_left S.start.le])
  have hi := U.gap_clock v
  have hj := hi.indicator (measurableSet_Icc (a := S.δ) (b := D.T))
  refine (integral_mono_ae hi (hi'.fun_add hj) ?_).trans ?_
  · filter_upwards [U.good_times] with t h
    have hh := U.gap_bounds v h
    by_cases h' : t ≤ S.δ
    · rw [show early t = 2 from indicator_of_mem (show t ∈ Icc 0 S.δ from ⟨h.date.1.le,h'⟩) _]
      exact hh.2.trans (le_add_of_nonneg_right
        (indicator_nonneg (fun _ _ => integral_nonneg (fun _ => abs_nonneg _)) _))
    rw [indicator_of_mem (show t ∈ Icc S.δ D.T from ⟨(lt_of_not_ge h').le,h.date.2⟩)]
    exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => by norm_num) _)
  rw [integral_add hi' hj,integral_indicator (measurableSet_Icc (a := S.δ) (b := D.T)),Model.clock,
    Measure.restrict_restrict_of_subset (show Icc S.δ D.T ⊆ Icc 0 (D.model P).T from
      Icc_subset_Icc S.start.le le_rfl)]
  exact add_le_add he le_rfl
end Quadratic.Construction
end
end LSV.Calibration.CIR
