/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.CIR.Sequence

/-!
# Uniform integrability of the first factor moment and tightness including the initial law
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace LSV.Calibration.CIR
noncomputable section

open V5 (tests penalty penalty_pos)
variable {D : Market} {P : Parameters} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → smoothCompactTests}

namespace Sequence
variable (F : Sequence D P μ φ)

def budget := max F.K (∫ z, F.U.U z.2 ∂(μ : Measure (ℝ × ℝ)))

theorem law_zero (n : ℕ) : F.law n 0 = μ := by simp [law]

theorem law_fst (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 D.T) :
    (F.law n t).map Prod.fst = F.Z.Q t := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    rw [F.law_zero]
    exact F.Z.initial_price.symm
  rw [law,dite_eq_left (show t ∈ Ioc 0 D.T from ⟨h,ht.2⟩)]
  exact Stage.joint_fst _ _ _ _

theorem controlled (n : ℕ) (s : ℝ) : F.law n s ∈ F.U.controlled D.T F.Z.Q F.budget := by
  by_cases hs : s ∈ Ioc 0 D.T
  · let t : D.Time := ⟨s,hs⟩
    rw [law,dite_eq_left hs]
    obtain ⟨hi,he⟩ := (F.A n).joint_potential (F.Z.Q s) (D.temp F.m t) (F.dual n t)
    exact ⟨((F.A n).joint_positive _ _ _).mono fun _ hz => hz.le,s,Ioc_subset_Icc_self hs,
      (F.A n).joint_fst _ _ _,hi,he.le.trans ((F.split_bound n t).1.trans (le_max_left _ _))⟩
  rw [law,dite_eq_right hs]
  exact ⟨F.initial.1,0,⟨le_rfl,D.pos.le⟩,F.Z.initial_price.symm,F.initial.2,le_max_right _ _⟩

theorem compact_laws : ∃ K : Set (ProbabilityMeasure (ℝ × ℝ)), IsCompact K ∧
    (∀ ν ∈ K, ∀ᵐ z ∂(ν : Measure (ℝ × ℝ)), 0 ≤ z.2) ∧ ∀ n t, F.law n t ∈ K := by
  obtain ⟨K,hK,hs,hh⟩ := F.U.compact_laws (T := D.T) F.equation.1.continuousOn F.budget
  exact ⟨K,hK,hh,fun n t => hs (F.controlled n t)⟩

/-- Uniform in rank and date, including at the initial singular measure. -/
theorem first_tail {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ R in atTop, ∀ (n : ℕ) (t : ℝ),
      (∫ z in {z : ℝ × ℝ | R < z.2}, z.2 ∂(F.law n t : Measure (ℝ × ℝ))) ≤ ε := by
  have hb : 0 < F.budget := F.bound_pos.trans_le (le_max_left _ _)
  obtain ⟨a,ha⟩ := eventually_atTop.1 (F.superlinear.eventually (eventually_ge_atTop (F.budget/ε)))
  filter_upwards [eventually_ge_atTop (max 0 a)] with R hR n t
  obtain ⟨hl,_,_,_,hi,hh⟩ := F.controlled n t
  let ν := (F.law n t : Measure (ℝ × ℝ))
  have hg : ∀ᵐ z ∂ν, 0 ≤ F.U.U z.2 :=
    hl.mono fun z hz => (add_nonneg zero_le_one hz).trans (F.U.growth z.2 hz)
  have hj : Integrable Prod.snd ν := by
    refine hi.mono' measurable_snd.aestronglyMeasurable ?_
    filter_upwards [hl] with z hz
    rw [Real.norm_of_nonneg hz]
    exact (le_add_of_nonneg_left zero_le_one).trans (F.U.growth _ hz)
  have hsub : (∫ z in {z : ℝ × ℝ | R < z.2}, F.U.U z.2 ∂ν) ≤ F.budget :=
    (setIntegral_le_integral hi hg).trans hh
  have hm := integral_mono_ae (hj.integrableOn.const_mul (F.budget/ε)) hi.integrableOn
    (μ := ν.restrict {z : ℝ × ℝ | R < z.2}) (by
      filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const measurable_snd)]
        with z hz
      have hy : 0 < z.2 := (le_max_left _ _).trans_lt (hR.trans_lt hz)
      exact (le_div_iff₀ hy).mp (ha _ ((le_max_right _ _).trans (hR.trans hz.le))))
  rw [integral_const_mul] at hm
  refine (mul_le_mul_iff_right₀ (div_pos hb he)).mp ((hm.trans hsub).trans_eq ?_)
  rw [div_mul_cancel₀ _ he.ne']

end Sequence

end
end LSV.Calibration.CIR
