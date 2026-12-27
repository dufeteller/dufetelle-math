/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.DissipationRate

/-!
# Integrated gradient budget

A joint estimate on the physical cylinder follows from the dissipative
inequality at regular times. The initial window is extended by zero.
Neither the entropy nor the spatial gradients of the initial law occur.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
  {φ : ℕ → InteriorTest d} {L : ℝ} {Q : ℝ → ProbabilityMeasure ℝ}

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)

theorem gradientMass_measurable (n : ℕ) : Measurable (S.gradientMass q n) := by
  have hm : Measurable (fun z : Point => S.gradientDensity q n ((z.1,z.2.1),z.2.2)) :=
    (S.gradient_measurable q n).comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := d.plane)).measurable

theorem gradient_off (n : ℕ) {t : ℝ} (ht : t ∉ Icc (S.W n).τ d.T) :
    Model.slice (S.gradientDensity q n) t = 0 := by
  funext z
  simp [Model.slice,gradientDensity,density,Window.joint,ht]

theorem gradient_window (he : S.EnergyBalance) (h : S.Dissipative q) (n : ℕ) :
    IntegrableOn (S.gradientMass q n) (Icc (S.W n).τ d.T) ∧
    d.margin/2 * (∫ t in Ioc (S.W n).τ d.T, S.gradientMass q n t) ≤
      exp (2*P.C*d.T) * (S.energy n (S.W n).τ + offset P L) := by
  let a := (S.W n).τ
  let k := 2*P.C
  let F := fun t => S.energy n t + offset P L
  let g := fun t => d.margin/2 * S.gradientMass q n t
  have ha := (S.W n).hτ
  have hk : 0 ≤ k := mul_nonneg (by norm_num) P.C_pos.le
  have hc : AbsolutelyContinuousOnInterval F a d.T := by
    simpa only [F,AbsolutelyContinuousOnInterval,dist_add_right] using (he n).2.2.1
  have hd := (he n).2.2.2.mono fun t ht => ht.add_const (offset P L)
  have hi : IntegrableOn F (Icc a d.T) := by
    have hh := hc.continuousOn
    rw [uIcc_of_le ha.2] at hh
    exact hh.integrableOn_Icc
  have hp (t : ℝ) : 0 ≤ g t :=
    mul_nonneg (half_pos d.margin_pos).le (S.gradientMass_nonneg q n t)
  have hh : ∀ᵐ t ∂volume.restrict (Icc a d.T), S.energyRate n t + g t ≤ k * F t := by
    filter_upwards [h n,ae_restrict_mem measurableSet_Icc] with t ht ht'
    exact (add_le_add_left (le_add_of_nonneg_right
      (S.confinement_nonneg q n t ⟨ha.1.le.trans ht'.1,ht'.2⟩)) _).trans ht.2
  have hj : IntegrableOn g (Icc a d.T) := by
    refine ((hi.const_mul k).sub (he n).1).mono'
      (measurable_const.mul (S.gradientMass_measurable q n)).aestronglyMeasurable ?_
    filter_upwards [hh] with t ht
    rw [Real.norm_of_nonneg (hp t)]
    exact le_sub_iff_add_le'.mpr ht
  have hu := discounted_bound ha.1.le ha.2 hk hc hd (fun t _ => S.corrected_lower n t)
    hj (ae_of_all _ hp) hh d.T (right_mem_Icc.mpr ha.2)
  have hg := hj.div_const (d.margin/2)
  have hs : (fun t => g t / (d.margin/2)) = S.gradientMass q n := by
    funext t
    exact mul_div_cancel_left₀ _ (half_pos d.margin_pos).ne'
  rw [hs] at hg
  refine ⟨hg,?_⟩
  rw [← integral_const_mul]
  exact (le_add_of_nonneg_left (S.corrected_lower n d.T)).trans hu

theorem gradient_cylinder (he : S.EnergyBalance) (h : S.Dissipative q) (n : ℕ) :
    Integrable (S.gradientDensity q n) d.cylinder ∧
    (∫ z, S.gradientDensity q n z ∂d.cylinder) =
      ∫ t in Ioc (S.W n).τ d.T, S.gradientMass q n t := by
  let a := (S.W n).τ
  let J := (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)).symm
  have hm : MeasurePreserving J (d.clock.prod d.plane) d.cylinder := by
    unfold Model.cylinder
    rw [d.base_eq]
    exact (measurePreserving_prodAssoc d.clock (volume : Measure ℝ) d.factor).symm _
  have hs : Icc a d.T ⊆ Icc 0 d.T := Icc_subset_Icc_left (S.W n).hτ.1.le
  have hj : Function.support (S.gradientMass q n) ⊆ Icc a d.T := by
    apply Function.support_subset_iff'.mpr
    intro t ht
    rw [gradientMass,S.gradient_off q n ht]
    exact integral_zero _ _
  have hi : Integrable (S.gradientMass q n) d.clock := by
    rw [← integrableOn_iff_integrable_of_support_subset hj,IntegrableOn,Model.clock,
      Measure.restrict_restrict_of_subset hs]
    exact (S.gradient_window q he h n).1
  have hh : Integrable (S.gradientDensity q n ∘ J) (d.clock.prod d.plane) := by
    apply (integrable_prod_iff ((S.gradient_measurable q n).comp hm.measurable).aestronglyMeasurable).mpr
    constructor
    · have ha := (ae_restrict_iff' measurableSet_Icc).mp (h n)
      filter_upwards [ae_restrict_of_ae ha] with t ht
      change Integrable (Model.slice (S.gradientDensity q n) t) d.plane
      by_cases ht' : t ∈ Icc a d.T
      · exact (ht ht').1
      rw [S.gradient_off q n ht']
      exact integrable_zero _ _ _
    · refine hi.congr (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun z => ?_))
      exact (Real.norm_of_nonneg (S.gradient_nonneg q n (J (t,z)))).symm
  refine ⟨(hm.integrable_comp_emb J.measurableEmbedding).mp hh,?_⟩
  rw [← hm.integral_comp J.measurableEmbedding]
  refine (integral_prod _ hh).trans ?_
  change (∫ t, S.gradientMass q n t ∂d.clock) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (Function.support_subset_iff'.mp hj),
    Model.clock,Measure.restrict_restrict_of_subset hs,
    setIntegral_congr_set (Ioc_ae_eq_Icc (a := a) (b := d.T))]

theorem uniform_gradients (he : S.EnergyBalance) (h : S.Dissipative q) :
    ∃ C : ℝ, ∀ n, Integrable (S.gradientDensity q n) d.cylinder ∧
      (∫ z, S.gradientDensity q n z ∂d.cylinder) ≤ C := by
  obtain ⟨C,hC⟩ := S.uniform_budget q he (mul_nonneg (by norm_num) P.C_pos.le)
    (S.rate_of_dissipation q h)
  refine ⟨exp (2*P.C*d.T)*C / (d.margin/2),fun n => ?_⟩
  obtain ⟨hi,hh⟩ := S.gradient_cylinder q he h n
  refine ⟨hi,?_⟩
  rw [hh,le_div_iff₀' (half_pos d.margin_pos)]
  exact (S.gradient_window q he h n).2.trans (mul_le_mul_of_nonneg_left
    ((hC n).1 _ (left_mem_Icc.mpr (S.W n).hτ.2)) (exp_pos _).le)

end Approximation
end
end LSV.Interval
