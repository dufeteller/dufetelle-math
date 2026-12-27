/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.UniformBudget
import LSV.Interval.LimitBalance
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Compact containment inside the open strip

The compact sets in Prokhorov's theorem are chosen *inside* the
strip. This ensures that all laws in the resulting compact family,
including the weak limits, are carried by the physical interval.
-/

open MeasureTheory Set Real Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {Q : ℝ → ProbabilityMeasure ℝ}

def Model.Lives (d : Model) (ν : ProbabilityMeasure (ℝ × ℝ)) : Prop :=
  ∀ᵐ z ∂(ν : Measure (ℝ × ℝ)), z.2 ∈ d.I

def Potential.controlled (P : Potential d) (Q : ℝ → ProbabilityMeasure ℝ) (M : ℝ) :=
  {ν : ProbabilityMeasure (ℝ × ℝ) | d.Lives ν ∧
    ∃ t ∈ Icc 0 d.T, ν.map Prod.fst = Q t ∧
      Integrable (fun z => P.U (t,z.2)) (ν : Measure (ℝ × ℝ)) ∧
      (∫ z, P.U (t,z.2) ∂(ν : Measure (ℝ × ℝ))) ≤ M}

theorem Potential.factor_tail (P : Potential d) (Q : ℝ → ProbabilityMeasure ℝ)
    (M ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set ℝ, IsCompact K ∧ K ⊆ d.I ∧
      ∀ ν ∈ P.controlled Q M, (ν : Measure (ℝ × ℝ)) (Prod.snd ⁻¹' Kᶜ) ≤ ENNReal.ofReal ε := by
  let N := (|M|+1)/ε
  have hn : 0 < N := by unfold N; positivity
  obtain ⟨K,hK,hs,hh⟩ := P.proper N
  refine ⟨K,hK,hs,?_⟩
  rintro ν ⟨hl,t,ht,_,hi,h⟩
  let m := (ν : Measure (ℝ × ℝ))
  have hg : 0 ≤ᵐ[m] (fun z => P.U (t,z.2)) := hl.mono fun _ hy => (P.pos ht hy).le
  have ht' := (mul_meas_ge_le_integral_of_nonneg hg hi N).trans h
  have hu : m.real {z | N ≤ P.U (t,z.2)} ≤ ε := by
    refine (mul_le_mul_iff_right₀ hn).mp (ht'.trans ?_)
    unfold N
    rw [div_mul_cancel₀ _ hε.ne']
    linarith [le_abs_self M]
  have hs' : m (Prod.snd ⁻¹' Kᶜ) ≤ m {z | N ≤ P.U (t,z.2)} := by
    apply measure_mono_ae
    filter_upwards [hl] with z hz h'
    exact le_of_not_ge fun h'' => h' (hh t ht z.2 hz h'')
  exact hs'.trans (by
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top m _)]
      using ENNReal.ofReal_le_ofReal hu)


theorem Potential.strip_tail (P : Potential d) (hQ : ContinuousOn Q (Icc 0 d.T))
    (M : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set (ℝ × ℝ), IsCompact K ∧ (∀ z ∈ K, z.2 ∈ d.I) ∧
      ∀ ν ∈ P.controlled Q M, (ν : Measure (ℝ × ℝ)) Kᶜ ≤ ε := by
  obtain ⟨r,_,hr,hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hh := half_pos (ENNReal.ofReal_pos.mp hr)
  have hc := isCompact_Icc.image_of_continuousOn hQ
  have ht := isTightMeasureSet_of_isCompact_closure hc.closure
  obtain ⟨J,hJ,hj⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    _ (ENNReal.ofReal_pos.mpr hh)
  obtain ⟨K,hK,hs,hk⟩ := P.factor_tail Q M _ hh
  refine ⟨J ×ˢ K,hJ.prod hK,fun _ hz => hs hz.2,fun ν hν => ?_⟩
  have hfst : (ν : Measure (ℝ × ℝ)) (Prod.fst ⁻¹' Jᶜ) ≤ ENNReal.ofReal (r/2) := by
    obtain ⟨_,t,h,he,_⟩ := hν
    have hh' := hj _ ⟨Q t,⟨t,h,rfl⟩,rfl⟩
    rw [← he,ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_fst
      hJ.measurableSet.compl] at hh'
    exact hh'
  have hu : (J ×ˢ K)ᶜ ⊆ Prod.fst ⁻¹' Jᶜ ∪ Prod.snd ⁻¹' Kᶜ := by
    intro z hz
    exact or_iff_not_imp_left.mpr fun h h' => hz ⟨not_not.mp h,h'⟩
  refine (measure_mono hu).trans ((measure_union_le _ _).trans
    ((add_le_add hfst (hk ν hν)).trans ?_))
  rw [← ENNReal.ofReal_add hh.le hh.le,add_halves]
  exact hr'.le

theorem Potential.compact_laws (P : Potential d) (hQ : ContinuousOn Q (Icc 0 d.T)) (M : ℝ) :
    ∃ K : Set (ProbabilityMeasure (ℝ × ℝ)), IsCompact K ∧
      P.controlled Q M ⊆ K ∧ ∀ ν ∈ K, d.Lives ν := by
  obtain ⟨u,_,hu,hlim⟩ : ∃ u : ℕ → ℝ≥0, StrictAnti u ∧
    (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) := exists_seq_strictAnti_tendsto 0
  choose K hK hs hk using fun n => P.strip_tail hQ M _ (ENNReal.coe_pos.mpr (hu n))
  refine ⟨_,isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hlim hK
    (Or.inl inferInstance),?_,?_⟩
  · intro ν hν n
    exact ENNReal.coe_le_coe.mp (by rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
                                    exact hk n ν hν)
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

end
end LSV.Interval
