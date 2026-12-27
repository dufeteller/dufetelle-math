/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.FamilyTail

/-!
# Uniform compact containment for the family of joint marginal curves
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5.Parabolic (Field)
open LSV.Interval (Cylinder Model PriceDensity Strong)
namespace Regularization
open Quadratic (Construction)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)} {m : ℕ}
  {p K : ℝ} {k : ℝ≥0}

namespace Family
section
variable (F : Family D P μ m) {n : ℕ} {t x δ R : ℝ}

open Sequence.Limit.WeakSolution (secondBudget)
variable (hi : Integrable (fun z => z.2^2) (μ : Measure (ℝ × ℝ)))


include hi

theorem moment_two (n : ℕ) (ht : t ∈ Icc 0 D.T) :
    Integrable (fun z => z.2^2) (F.ν n t : Measure (ℝ × ℝ)) ∧
    (∫ z, z.2^2 ∂(F.ν n t : Measure (ℝ × ℝ))) ≤ secondBudget P μ :=
  (F.U n).solution.second_moment (F.U n).core hi ht

theorem first (n : ℕ) (ht : t ∈ Icc 0 D.T) :
    Integrable (fun z => |z.2|) (F.ν n t : Measure (ℝ × ℝ)) ∧
    (∫ z, |z.2| ∂(F.ν n t : Measure (ℝ × ℝ))) ≤ 1+secondBudget P μ :=
  (F.U n).solution.first_moment (F.U n).core hi ht

theorem controlled (n : ℕ) (ht : t ∈ Icc 0 D.T) :
    F.ν n t ∈ Quadratic.potential.controlled D.T (F.Q n) (2+secondBudget P μ) := by
  obtain ⟨hj,hb⟩ := F.moment_two hi n ht
  refine ⟨F.joint_lives n t,t,ht,F.projected n ht,(integrable_const _).add hj,?_⟩
  change (∫ z, 2+z.2^2 ∂(F.ν n t : Measure (ℝ × ℝ))) ≤ _
  rw [integral_add (integrable_const _) hj,integral_const,probReal_univ,one_smul]
  exact add_le_add le_rfl hb

end

variable {reg : Regime} (F : Family D P μ m reg) {n : ℕ} {t x δ R : ℝ}

open Sequence.Limit.WeakSolution (secondBudget)
variable (hi : Integrable (fun z => reg.moment z.2) (μ : Measure (ℝ × ℝ)))


include hi

theorem absolute_first (n : ℕ) (ht : t ∈ Icc 0 D.T) :
    Integrable (fun z => |z.2|) (F.ν n t : Measure (ℝ × ℝ)) ∧
    (∫ z, |z.2| ∂(F.ν n t : Measure (ℝ × ℝ))) ≤ 1+reg.bound P μ := by
  cases reg with
  | quadratic => exact F.first hi n ht
  | linear _ =>
    obtain ⟨hj,hb⟩ := (F.U n).solution.linear_moment (F.U n).core hi ht
    exact ⟨hj,hb.trans (le_add_of_nonneg_left zero_le_one)⟩

theorem joint_tail (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ (∀ z ∈ K, 0 ≤ z.2) ∧
      ∀ n t, t ∈ Icc 0 D.T → (F.ν n t : Measure (ℝ × ℝ)) Kᶜ ≤ ε := by
  obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hh := half_pos (ENNReal.ofReal_pos.mp hr)
  obtain ⟨R,_,hR⟩ := F.price_tail hh
  let M := 1+reg.bound P μ
  let J := Icc (-R) R
  let K := Icc 0 ((|M|+1)/(r/2))
  refine ⟨J ×ˢ K,isCompact_Icc.prod isCompact_Icc,fun _ hz => hz.2.1,?_⟩
  intro n t ht
  have hfst := hR n t ht
  rw [← F.projected n ht,ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_fst
    measurableSet_Icc.compl] at hfst
  have hsnd : (F.ν n t : Measure (ℝ × ℝ)) (Prod.snd ⁻¹' Kᶜ) ≤ ENNReal.ofReal (r/2) := by
    let ν := (F.ν n t : Measure (ℝ × ℝ))
    have hN : 0 < (|M|+1)/(r/2) := by positivity
    have hl := F.joint_lives n t
    obtain ⟨hj,hb⟩ := F.absolute_first hi n ht
    have hg : 0 ≤ᵐ[ν] (fun z => |z.2|) :=
      ae_of_all _ fun z => abs_nonneg _
    have hu := (mul_meas_ge_le_integral_of_nonneg hg hj ((|M|+1)/(r/2))).trans hb
    have hx : ν.real {z | (|M|+1)/(r/2) ≤ |z.2|} ≤ r/2 := by
      refine (mul_le_mul_iff_right₀ hN).mp (hu.trans ?_)
      rw [div_mul_cancel₀ _ hh.ne']
      exact (le_abs_self M).trans (le_add_of_nonneg_right one_pos.le)
    apply le_trans _ (show ν {z | (|M|+1)/(r/2) ≤ |z.2|} ≤ _ from by
      simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top ν _)] using
        ENNReal.ofReal_le_ofReal hx)
    apply measure_mono_ae
    filter_upwards [hl] with z hz h'
    exact le_of_not_ge fun h'' => h' (show z.2 ∈ K from
      ⟨hz,by linarith [le_abs_self z.2]⟩)
  have hu : (J ×ˢ K)ᶜ ⊆ Prod.fst ⁻¹' Jᶜ ∪ Prod.snd ⁻¹' Kᶜ :=
    fun z hz => or_iff_not_imp_left.mpr fun h h' => hz ⟨not_not.mp h,h'⟩
  refine (measure_mono hu).trans ((measure_union_le _ _).trans
    ((add_le_add hfst hsnd).trans ?_))
  rw [← ENNReal.ofReal_add hh.le hh.le,add_halves]
  exact hr'.le

theorem compact_laws :
    ∃ K : Set (ProbabilityMeasure (ℝ × ℝ)), IsCompact K ∧
      (∀ n t, t ∈ Icc 0 D.T → F.ν n t ∈ K) ∧
      ∀ ν ∈ K, ∀ᵐ z ∂(ν : Measure (ℝ × ℝ)), 0 ≤ z.2 := by
  obtain ⟨u,_,hu,hlim⟩ : ∃ u : ℕ → ℝ≥0, StrictAnti u ∧
    (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) := exists_seq_strictAnti_tendsto 0
  choose K hK hs hk using fun n => F.joint_tail hi _ (ENNReal.coe_pos.mpr (hu n))
  refine ⟨_,isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hlim hK
    (Or.inl inferInstance),?_,?_⟩
  · intro i t ht n
    exact ENNReal.coe_le_coe.mp (by rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
                                    exact hk n i t ht)
  · intro ν hν
    apply ae_iff.mpr
    apply le_zero_iff.mp
    have hlim' : Tendsto (fun n => (u n : ℝ≥0∞)) atTop (𝓝 0) :=
      by simpa using ENNReal.tendsto_coe.mpr hlim
    apply ge_of_tendsto hlim'
    refine Eventually.of_forall fun n => ?_
    have h := ENNReal.coe_le_coe.mpr (hν n)
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h
    refine le_trans (measure_mono ?_) h
    exact fun z hz h' => hz (hs n z h')

end Family

end Regularization

end
end LSV.Calibration.CIR
