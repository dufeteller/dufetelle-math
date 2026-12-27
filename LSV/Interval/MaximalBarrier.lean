/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.MartingaleMaximal

/-!
# An integrable nonnegative barrier on continuous paths

Work directly with the set-integral inequalities. On a finite
set of times, charge paths crossing the level at the earliest time
and repeat on its complement. Continuity then suffices for arbitrary
times, even if the hitting event has not been proved measurable.
-/

open MeasureTheory Set Filter TopologicalSpace
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {ι Ω : Type*} [LinearOrder ι] [MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {F : Filtration ι (inferInstance : MeasurableSpace Ω)}
  {X : ι → Ω → ℝ}

structure Barrier (μ : Measure Ω) (F : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) : Prop where
  adapted : ∀ t, Measurable[F t] (X t)
  integrable : ∀ t, Integrable (X t) μ
  positive : ∀ t, ∀ᵐ z ∂μ, 0 ≤ X t z
  decrease : ∀ s t, s ≤ t → ∀ A, MeasurableSet[F s] A →
    (∫ z in A, X t z ∂μ) ≤ ∫ z in A, X s z ∂μ

namespace Barrier
variable (h : Barrier μ F X) {a : ℝ} (ha : 0 < a)

include h ha

theorem finite_max (I : Finset ι) (s : ι) (hs : ∀ t ∈ I, s ≤ t)
    (A : Set Ω) (hA : MeasurableSet[F s] A) :
    μ.real (A ∩ {z | ∃ t ∈ I, a < X t z}) * a ≤ ∫ z in A, X s z ∂μ := by
  induction I using Finset.strongInductionOn generalizing s A with
  | _ I ih =>
    by_cases hn : I.Nonempty
    · let t := I.min' hn
      have ht : t ∈ I := I.min'_mem hn
      let B := {z | a < X t z}
      have hb : MeasurableSet[F t] B := measurableSet_lt measurable_const (h.adapted t)
      have hb' := F.le t B hb
      have hA' := F.mono (hs t ht) A hA
      have h₁ : μ.real (A ∩ B) * a ≤ ∫ z in A ∩ B, X t z ∂μ := by
        rw [← smul_eq_mul,← setIntegral_const]
        exact setIntegral_mono_on (integrable_const _).integrableOn (h.integrable t).integrableOn
          ((F.le t A hA').inter hb') fun _ hz => le_of_lt hz.2
      have h₂ := ih (I.erase t) (Finset.erase_ssubset ht) t
        (fun u hu => I.min'_le u (Finset.mem_of_mem_erase hu)) (A \ B) (hA'.diff hb)
      have hi : A ∩ {z | ∃ u ∈ I, a < X u z} ⊆
          (A ∩ B) ∪ ((A \ B) ∩ {z | ∃ u ∈ I.erase t, a < X u z}) := by
        rintro z ⟨hz,u,hu,he⟩
        by_cases h' : z ∈ B
        · exact Or.inl ⟨hz,h'⟩
        exact Or.inr ⟨⟨hz,h'⟩,u,Finset.mem_erase.mpr ⟨by rintro rfl; exact h' he,hu⟩,he⟩
      apply le_trans _ (h.decrease s t (hs t ht) A hA)
      rw [← integral_inter_add_sdiff hb' (h.integrable t).integrableOn]
      refine (mul_le_mul_of_nonneg_right
        ((measureReal_mono hi).trans (measureReal_union_le _ _)) ha.le).trans ?_
      rw [add_mul]
      exact add_le_add h₁ h₂
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.notMem_empty,false_and,
        exists_false,ofPred_false,inter_empty,measureReal_empty,zero_mul]
      exact integral_nonneg_of_ae (ae_restrict_of_ae (h.positive s))

theorem continuous_max [TopologicalSpace ι] [SeparableSpace ι]
    (hc : ∀ z, Continuous (fun t => X t z)) (s : ι) (hs : ∀ t, s ≤ t) :
    μ {z | ∃ t, a < X t z} ≤ ENNReal.ofReal ((∫ z, X s z ∂μ) / a) := by
  let : Nonempty ι := ⟨s⟩
  let G := fun n => (Finset.range n).image (denseSeq ι)
  let A := fun n => {z | ∃ t ∈ G n, a < X t z}
  have hh (n : ℕ) : μ (A n) ≤ ENNReal.ofReal ((∫ z, X s z ∂μ) / a) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A n))]
    apply ENNReal.ofReal_le_ofReal
    apply (le_div_iff₀ ha).mpr
    simpa only [univ_inter,setIntegral_univ,A,Measure.real] using
      h.finite_max ha (G n) s (fun t _ => hs t) univ MeasurableSet.univ
  apply le_trans _ (LSV.measure_eventually_mem_le μ A _ hh)
  apply measure_mono
  rintro z ⟨t,ht⟩
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ι).exists_mem_open
    (isOpen_lt continuous_const (hc z)) ⟨t,ht⟩
  filter_upwards [eventually_gt_atTop n] with k hk
  exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk),hn⟩

end Barrier

theorem ae_of_barriers [TopologicalSpace ι] [SeparableSpace ι]
    (s : ι) (hs : ∀ t, s ≤ t) (E : ι → Ω → Prop) (M : ℝ)
    (hb : ∀ a : ℝ, 0 < a → ∃ V : ι → Ω → ℝ, Barrier μ F V ∧
      (∀ z, Continuous (fun t => V t z)) ∧ (∫ z, V s z ∂μ) ≤ M ∧
      ∀ t z, ¬ E t z → a < V t z) :
    ∀ᵐ z ∂μ, ∀ t, E t z := by
  let B := {z | ¬ ∀ t, E t z}
  change μ B = 0
  by_contra hn
  have hp := ENNReal.toReal_pos hn (measure_ne_top μ B)
  obtain ⟨a,ha⟩ := exists_gt (max (M / (μ B).toReal) 0)
  have hpos := (le_max_right _ _).trans_lt ha
  obtain ⟨V,h,hc,hM,hE⟩ := hb a hpos
  have hi : B ⊆ {z | ∃ t, a < V t z} := by
    intro z hz
    obtain ⟨t,ht⟩ := not_forall.mp hz
    exact ⟨t,hE t z ht⟩
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hi).trans (h.continuous_max hpos hc s hs))
  rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg_of_ae (h.positive s)) hpos.le)] at hh
  have h' := (le_div_iff₀ hpos).mp hh
  exact (not_lt_of_ge ((mul_comm _ _).trans_le (h'.trans hM)))
    ((div_lt_iff₀ hp).mp ((le_max_left _ _).trans_lt ha))

end
end LSV.Interval
