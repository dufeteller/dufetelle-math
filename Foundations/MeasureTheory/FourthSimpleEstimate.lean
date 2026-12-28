/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.MeasureTheory.IntegralFeedback

/-! Fourth-moment estimates by summing generator bounds on events at the initial date. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology

set_option autoImplicit false

namespace DufetelleMath.MeasureTheory

variable {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω] {P : Measure Ω}

private theorem simple_partition_integral (X : Ω → E) (hX : Measurable X)
    (p : SimpleFunc E ℝ) (g : ℝ → Ω → ℝ)
    (hi : Integrable (fun ω => g (p (X ω)) ω) P) :
    (∑ a ∈ p.range, ∫ ω in X ⁻¹' (p ⁻¹' {a}), g a ω ∂P) =
      ∫ ω, g (p (X ω)) ω ∂P := by
  let A (a : ℝ) := X ⁻¹' (p ⁻¹' {a})
  have hm (a : ℝ) : MeasurableSet (A a) := hX (p.measurableSet_fiber a)
  have he : (⋃ a ∈ p.range, A a) = univ := by
    refine eq_univ_of_forall fun ω => ?_
    exact mem_iUnion₂.mpr ⟨p (X ω),p.mem_range_self _,rfl⟩
  have hd : (↑p.range : Set ℝ).Pairwise (fun a b => Disjoint (A a) (A b)) := by
    intro a _ b _ hab
    refine disjoint_left.mpr fun ω ha hb => ?_
    exact hab (Eq.trans (show p (X ω) = a from ha).symm hb)
  have ht := integral_biUnion_finset (μ := P) (f := fun ω => g (p (X ω)) ω)
    p.range (fun a _ => hm a) hd (fun _ _ => hi.integrableOn)
  rw [he,setIntegral_univ] at ht
  refine Eq.trans ?_ ht.symm
  refine Finset.sum_congr rfl fun a _ => setIntegral_congr_fun (hm a) fun ω hω => ?_
  exact congrArg (fun x => g x ω) (show p (X ω) = a from hω).symm

variable [IsProbabilityMeasure P] {X : ℝ → Ω → E} {f : E → ℝ} {Y : ℝ → Ω → ℝ}
  {h M K L : ℝ}

private theorem fourth_bounded (hX : ∀ t ∈ Icc 0 h, Measurable (X t))
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ L)
    {p : E → ℝ} (hp : Measurable p) (hpb : ∀ z, ‖p z‖ ≤ L)
    {u : ℝ} (hu : u ∈ Icc 0 h) (hh : 0 < h) :
    Integrable (fun ω => (f (X u ω) - p (X 0 ω))^4) P ∧
    (∫ ω, (f (X u ω) - p (X 0 ω))^4 ∂P) ≤ (L+L)^4 := by
  have hm := (((hf.comp (hX u hu)).sub (hp.comp (hX 0 (left_mem_Icc.mpr hh.le)))).pow_const 4)
  have hB (ω : Ω) : ‖(f (X u ω) - p (X 0 ω))^4‖ ≤ (L+L)^4 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hb _) (hpb _))) _
  have hi := Integrable.of_bound (μ := P) hm.aestronglyMeasurable ((L+L)^4) (ae_of_all _ hB)
  refine ⟨hi,?_⟩
  exact (integral_mono hi (integrable_const ((L+L)^4))
    (fun ω => (le_abs_self _).trans (hB ω))).trans_eq (integral_const _ |>.trans (by simp))

/-- The eventwise inequality has a common scale h. The cost Y has only an
integrated uniform bound. Summing before estimating keeps the constant
independent of the number of cells of the simple approximation. -/
theorem fourth_estimate_simple (hh : 0 < h) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hX : ∀ t ∈ Icc 0 h, Measurable (X t)) (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ L)
    (hY : ∀ u ∈ Ioc 0 h, Integrable (Y u) P ∧ (∫ ω, Y u ω ∂P) ≤ M)
    (he : ∀ (A : Set E), MeasurableSet A → ∀ a : ℝ,
      let m := fun u => ∫ ω in X 0 ⁻¹' A, (f (X u ω) - a)^4 ∂P
      ∃ g : ℝ → ℝ, IntegrableOn g (Ioc 0 h) ∧
        (∀ t ∈ Icc 0 h, m t - m 0 = ∫ u in Ioc 0 t, g u) ∧
        ∀ u ∈ Ioc 0 h, g u ≤ m u / (2*h) + K*h*(∫ ω in X 0 ⁻¹' A, Y u ω ∂P))
    (p : SimpleFunc E ℝ) (hp : ∀ z, ‖p z‖ ≤ L) :
    (∫ ω, (f (X h ω)-p (X 0 ω))^4 ∂P) ≤
      2*((∫ ω, (f (X 0 ω)-p (X 0 ω))^4 ∂P) + K*M*h^2) := by
  let S := fun u => ∫ ω, (f (X u ω)-p (X 0 ω))^4 ∂P
  let m := fun a u => ∫ ω in X 0 ⁻¹' (p ⁻¹' {a}), (f (X u ω)-a)^4 ∂P
  have hs : ∀ u ∈ Icc 0 h, (∑ a ∈ p.range, m a u) = S u := fun u hu =>
    simple_partition_integral _ (hX 0 (left_mem_Icc.mpr hh.le)) p
      (fun a ω => (f (X u ω)-a)^4) (fourth_bounded hX hf hb p.measurable hp hu hh).1
  have he' (a : ℝ) := he _ (p.measurableSet_fiber a) a
  let g (a : ℝ) := (he' a).choose
  have hg (a : ℝ) := (he' a).choose_spec
  refine integral_feedback_bound hh (mul_nonneg hK hM) S (fun u => ∑ a ∈ p.range, g a u)
    ⟨(L+L)^4,?_⟩ (integral_nonneg (fun _ => by positivity)) ?_ ?_ ?_
  · rintro _ ⟨t,ht,rfl⟩
    exact (fourth_bounded hX hf hb p.measurable hp ht hh).2
  · exact integrable_finsetSum _ (fun a _ => (hg a).1)
  · intro t ht
    rw [← hs t ht,← hs 0 (left_mem_Icc.mpr hh.le),← Finset.sum_sub_distrib,
      integral_finsetSum _ (fun a _ => (hg a).1.mono_set (Ioc_subset_Ioc_right ht.2))]
    exact Finset.sum_congr rfl (fun a _ => (hg a).2.1 t ht)
  intro u hu
  refine (Finset.sum_le_sum (s := p.range) fun a _ => (hg a).2.2 u hu).trans ?_
  have hY' := simple_partition_integral _ (hX 0 (left_mem_Icc.mpr hh.le)) p
    (fun _ => Y u) (hY u hu).1
  change (∑ a ∈ p.range, (m a u / (2*h) + K*h*(∫ ω in X 0 ⁻¹' (p ⁻¹' {a}), Y u ω ∂P))) ≤ _
  rw [Finset.sum_add_distrib,← Finset.sum_div,hs u (Ioc_subset_Icc_self hu),
    ← Finset.mul_sum,hY',mul_right_comm K M h]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hY u hu).2 (mul_nonneg hK hh.le)) _

end DufetelleMath.MeasureTheory
