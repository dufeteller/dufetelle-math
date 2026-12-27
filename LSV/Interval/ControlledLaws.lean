/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.Tightness

/-!
# Uniform containment of the genuine Galerkin laws

Before the window the auxiliary law is the initial law. This convention
does not modify the zero extension used to integrate the generator.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {Q : ℝ → ProbabilityMeasure ℝ}
  {φ : ℕ → InteriorTest d} {L : ℝ} {μ : ProbabilityMeasure (ℝ × ℝ)}

theorem Model.slice_lives (d : Model) (p : Cylinder → ℝ) (t : ℝ) :
    ∀ᵐ w ∂d.sliceLaw p t, w.2 ∈ d.I :=
  (withDensity_absolutelyContinuous _ _).ae_le (Measure.quasiMeasurePreserving_snd.ae d.ae_factor)

theorem Model.slice_measurable {p : Cylinder → ℝ} (hp : Measurable p) (t : ℝ) :
    Measurable (Model.slice p t) :=
  hp.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)

theorem slice_probability (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) :
    IsProbabilityMeasure (d.sliceLaw (S.density q n) t) := by
  obtain ⟨hi,hm,_⟩ := (S.W n).joint_slice q (S.θ n) (S.continuous n) ht
  exact withDensity_probability d.plane _ hi (ae_of_all _ fun _ => S.nonnegative q _ _) hm

open scoped Classical in
def law (n : ℕ) (t : ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  if ht : t ∈ Icc (S.W n).τ d.T then
    ⟨d.sliceLaw (S.density q n) t, S.slice_probability q n ht⟩ else μ

theorem law_eq (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) :
    (S.law q n t : Measure (ℝ × ℝ)) = d.sliceLaw (S.density q n) t := by
  unfold law
  erw [dite_eq_left ht]
  rfl

theorem law_moment (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) (f : InteriorTest d) :
    (∫ z, f.φ z ∂(S.law q n t : Measure (ℝ × ℝ))) = f.slice (S.density q n) t := by
  rw [S.law_eq q n ht,Model.sliceLaw,integral_withDensity_ofReal _ _
    (Model.slice_measurable (S.measurable q n) t).aemeasurable
    (ae_of_all _ fun _ => S.nonnegative q _ _)]
  rfl

theorem law_controlled {M : ℝ} (hM : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc (S.W n).τ d.T) :
    S.law q n t ∈ P.controlled Q ((M + offset P L) / (L / 2)) := by
  have he := S.law_eq q n ht
  refine ⟨?_,t,⟨(S.W n).hτ.1.le.trans ht.1,ht.2⟩,?_,?_⟩
  · rw [Model.Lives,he]
    exact d.slice_lives _ _
  · apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,he]
    exact ((S.W n).joint_slice q (S.θ n) (S.continuous n) ht).2.2
  obtain ⟨hi,h⟩ := (S.W n).joint_lower (S.θ n) q (S.continuous n) ht (penalty n)
  have hm := (Model.slice_measurable (S.measurable q n) t).aemeasurable (μ := d.plane)
  have h₀ (z : ℝ × ℝ) : 0 ≤ Model.slice (S.density q n) t z := S.nonnegative q _ _
  rw [he,Model.sliceLaw]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (h₀ _),smul_eq_mul]
    exact hi
  rw [integral_withDensity_ofReal _ _ hm (ae_of_all _ h₀)]
  have hl := (S.W n).hL
  rw [S.weight n] at h hl
  have hp := penalty_pos n
  exact (le_div_iff₀' (half_pos hl)).mpr
    ((le_add_of_nonneg_right (by positivity)).trans (h.trans (add_le_add_left (hM n t ht) _)))

theorem compact_laws (hQ : ContinuousOn Q (Icc 0 d.T)) (hμ : d.Lives μ)
    {M : ℝ} (hM : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M) :
    ∃ K : Set (ProbabilityMeasure (ℝ × ℝ)), IsCompact K ∧ μ ∈ K ∧
      (∀ ν ∈ K, d.Lives ν) ∧ ∀ n t, S.law q n t ∈ K := by
  obtain ⟨K,hK,hs,hh⟩ := P.compact_laws hQ ((M + offset P L) / (L / 2))
  refine ⟨insert μ K,hK.insert _,mem_insert _ _,?_,?_⟩
  · rintro ν (rfl | h)
    · exact hμ
    exact hh ν h
  · intro n t
    by_cases ht : t ∈ Icc (S.W n).τ d.T
    · exact mem_insert_of_mem _ (hs (S.law_controlled q hM n ht))
    unfold law
    erw [dite_eq_right ht]
    exact mem_insert _ _

end Approximation
end
end LSV.Interval
