/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.CIRFactorUniqueness
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Compact localization inside an arbitrary open scalar state space. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2300000

namespace LSV

/-- Distance from the complement of the factor domain, extended by one
when the entire line is the domain. -/
noncomputable def factorClearance (I : Set ℝ) (y : ℝ) : ℝ := by
  classical
  exact if Iᶜ.Nonempty then Metric.infDist y Iᶜ else 1

theorem factorClearance_continuous (I : Set ℝ) : Continuous (factorClearance I) := by
  classical
  unfold factorClearance
  split
  · exact Metric.continuous_infDist_pt Iᶜ
  · exact continuous_const

theorem factorClearance_pos_iff {I : Set ℝ} (hI : IsOpen I) (y : ℝ) :
    0 < factorClearance I y ↔ y ∈ I := by
  classical
  unfold factorClearance
  split
  · rename_i h
    simpa only [Set.notMem_compl_iff] using (hI.isClosed_compl.notMem_iff_infDist_pos h (x := y)).symm
  · rename_i h
    have hy : y ∈ I := by
      by_contra hn
      exact h ⟨y, hn⟩
    simp [hy]

/-- Compact factor subsets measured in the same radii as the two price
exit times. -/
def factorDomainCompact (I : Set ℝ) (R : ℝ) : Set ℝ :=
  Icc (-R) R ∩ {y | R⁻¹ ≤ factorClearance I y}

theorem factorDomainCompact_isCompact (I : Set ℝ) (R : ℝ) :
    IsCompact (factorDomainCompact I R) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const (factorClearance_continuous I))

theorem factorDomainCompact_subset {I : Set ℝ} (hI : IsOpen I) {R : ℝ} (hR : 0 < R) :
    factorDomainCompact I R ⊆ I := fun y hy =>
  (factorClearance_pos_iff hI y).1 ((inv_pos.mpr hR).trans_le hy.2)

theorem factorDomainCompact_positive_subset {R : ℝ} (hR : 0 < R) :
    factorDomainCompact (Ioi 0) R ⊆ Icc R⁻¹ R := by
  intro y hy
  have hp : 0 < y := factorDomainCompact_subset isOpen_Ioi hR hy
  have hc : factorClearance (Ioi 0) y ≤ y := by
    classical
    unfold factorClearance
    have h₀ : (0 : ℝ) ∈ (Ioi (0 : ℝ))ᶜ := by simp
    rw [ite_eq_left ⟨0,h₀⟩]
    simpa only [Real.dist_eq, sub_zero, abs_of_pos hp] using Metric.infDist_le_dist_of_mem (x := y) h₀
  exact ⟨hy.2.trans hc,hy.1.2⟩

/-- A pair of continuous planar processes can be stopped inside compact
price and factor strips, with every path remaining in the open factor
domain eventually unaffected by the stops. -/
theorem exists_open_factor_localizers
    {T : ℝ} (hT : 0 ≤ T) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℱ : Filtration (Icc (0 : ℝ) T) (inferInstance : MeasurableSpace Ω))
    (X Y : Ω → VectorPath T) (hX : StronglyAdapted ℱ (fun t ω => X ω t))
    (hY : StronglyAdapted ℱ (fun t ω => Y ω t))
    (I : Set ℝ) (hI : IsOpen I) (hXI : ∀ᵐ ω ∂μ, ∀ t, (X ω t).2 ∈ I) :
    ∃ χ : ℕ → Ω → Icc (0 : ℝ) T,
      (∀ n, IsStoppingTime ℱ (fun ω => (χ n ω : WithTop (Icc (0 : ℝ) T)))) ∧
      (∀ᵐ ω ∂μ, Monotone (χ · ω)) ∧
      (∀ᵐ ω ∂μ, ∃ N : ℕ, ∀ n ≥ N, (χ n ω).val = T) ∧
      (∀ n ω, χ n ω ≤ planarPathExit T hT (n + 1 : ℝ) (X ω)) ∧
      (∀ n ω, χ n ω ≤ planarPathExit T hT (n + 1 : ℝ) (Y ω)) ∧
      ∀ n, ∀ᵐ ω ∂μ, ∀ t : Icc (0 : ℝ) T, 0 < t.val →
        t ≤ χ n ω → (X ω t).2 ∈ factorDomainCompact I (n + 1 : ℝ) := by
  let : Fact (0 ≤ T) := ⟨hT⟩
  let F : Ω → C(Icc (0 : ℝ) T, ℝ) := fun ω =>
    ⟨fun t => factorClearance I (X ω t).2,
      (factorClearance_continuous I).comp (continuous_snd.comp (X ω).continuous)⟩
  let χX := fun (n : ℕ) ω => planarPathExit T hT (n + 1 : ℝ) (X ω)
  let χY := fun (n : ℕ) ω => planarPathExit T hT (n + 1 : ℝ) (Y ω)
  let χF := fun (n : ℕ) ω => positiveFactorExit hT (n + 1 : ℝ) (F ω)
  let χ := fun n ω => min (min (χX n ω) (χY n ω)) (χF n ω)
  have hF : StronglyAdapted ℱ (fun t ω => F ω t) :=
    fun t => (factorClearance_continuous I).comp_stronglyMeasurable (hX t).snd
  refine ⟨χ,?_,?_,?_,fun n ω => ?_,fun n ω => ?_,?_⟩
  · intro n
    simpa only [χ,χX,χY,χF,WithTop.coe_min] using
      ((planarPathExit_adapted ℱ X hX (n + 1)).min (planarPathExit_adapted ℱ Y hY (n + 1))).min
        (positiveFactorExit_isStoppingTime ℱ F hF (n + 1))
  · exact ae_of_all _ (fun ω m n hmn => by
      have hm : (m + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hmn
      exact min_le_min (min_le_min
        (energyLevelStop_mono_level (fun t (Z : VectorPath T) => ‖planarStoppedPath t Z‖) (X ω) hm)
        (energyLevelStop_mono_level (fun t (Z : VectorPath T) => ‖planarStoppedPath t Z‖) (Y ω) hm))
        (positiveFactorExit_mono hT (F ω) (by positivity) hm))
  · filter_upwards [hXI] with ω hω
    obtain ⟨N, hN⟩ := energyLevelStop_exhausts
      (fun t (Z : VectorPath T) => ‖planarStoppedPath t Z‖) planarStoppedPath_norm_monotone (X ω)
    obtain ⟨N', hN'⟩ := energyLevelStop_exhausts
      (fun t (Z : VectorPath T) => ‖planarStoppedPath t Z‖) planarStoppedPath_norm_monotone (Y ω)
    obtain ⟨K,hK⟩ := positiveFactorExit_exhausts hT (F ω)
      (fun t => (factorClearance_pos_iff hI _).2 (hω t))
    refine ⟨max (max N N') K, fun n hn => ?_⟩
    change min (min (χX n ω).val (χY n ω).val) (χF n ω).val = T
    have hm := (le_max_left (max N N') K).trans hn
    have hx := congrArg Subtype.val (hN n ((le_max_left N N').trans hm))
    have hy := congrArg Subtype.val (hN' n ((le_max_right N N').trans hm))
    change (χX n ω).val = T at hx
    change (χY n ω).val = T at hy
    rw [hx,hy,show (χF n ω).val = T from hK n ((le_max_right _ _).trans hn)]
    simp
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · intro n
    apply ae_of_all
    intro ω t ht hle
    have hx : t.val ≤ (χX n ω).val :=
      hle.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hf : t.val ≤ (χF n ω).val := hle.trans (min_le_right _ _)
    have he : scalarTimeClamp T hT t.val = t :=
      Subtype.ext (scalarTimeClamp_value T hT t.val t.property)
    have hb := norm_le_of_positive_time_before_planar_exit hT t.property ht (X ω) hx
    have h1 : (X ω t).2 ∈ Icc (-(n + 1 : ℝ)) (n + 1 : ℝ) := by
      rw [he] at hb
      exact abs_le.mp ((norm_snd_le _).trans hb)
    have h2 := (mem_Icc_of_positive_time_before_factor_exit hT t.property ht (F ω) hf).1
    rw [he] at h2
    exact ⟨h1,h2⟩

end LSV
