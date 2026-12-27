/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.JointScoreBound
import LSV.Interval.ZeroDensity

/-!
# Uniform weighted score moments on the full cylinder

The integrated estimate holds for every admissible exponent on the
same sequence. Extending by zero at times before the initial window
contributes no derivative or negative moment term.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {B : Bounds P D}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → InteriorTest d} {L : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ} {r : ℝ} {H : Target d}

def Model.spatialMass (d : Model) (p : Cylinder → ℝ) (t : ℝ) :=
  ∫ z, Model.slice p t z ∂d.plane

theorem Model.spatial_mass_integral {p : Cylinder → ℝ} (hi : Integrable p d.cylinder) :
    Integrable (d.spatialMass p) d.clock ∧
    (∫ t, d.spatialMass p t ∂d.clock) = ∫ z, p z ∂d.cylinder := by
  have hh := d.regroup_preserving.integrable_comp_of_integrable hi
  exact ⟨hh.integral_prod_left,(integral_prod _ hh).symm.trans
    (d.regroup_preserving.integral_comp Model.regroup.measurableEmbedding _)⟩

theorem Model.spatial_mass_bound {p : Cylinder → ℝ} {G : ℝ → ℝ}
    (hm : Measurable p) (hp : ∀ z, 0 ≤ p z) (hi : Integrable G d.clock)
    (h : ∀ᵐ t ∂d.clock, Integrable (Model.slice p t) d.plane ∧ d.spatialMass p t ≤ G t) :
    Integrable p d.cylinder ∧ (∫ z, p z ∂d.cylinder) ≤ ∫ t, G t ∂d.clock := by
  have he : Integrable p d.cylinder := by
    apply (d.regroup_preserving.integrable_comp hm.aestronglyMeasurable).mp
    have hh := (hm.comp d.regroup_preserving.measurable).norm.stronglyMeasurable
    refine (integrable_prod_iff (hm.comp d.regroup_preserving.measurable).aestronglyMeasurable).mpr
      ⟨h.mono fun _ ht => ht.1,hi.mono' hh.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards [h] with t ht
    simp only [Function.comp_apply,Real.norm_of_nonneg (hp _)]
    exact (Real.norm_of_nonneg (integral_nonneg (fun _ => hp _))).trans_le ht.2
  obtain ⟨hj,hk⟩ := Model.spatial_mass_integral he
  exact ⟨he,hk.symm.trans_le (integral_mono_ae hj hi (h.mono fun _ ht => ht.2))⟩

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)

def ScoreBudget (r : ℝ) : Prop := ∃ C : ℝ, ∀ n : ℕ,
  Integrable (S.scoreDensity q r n) d.cylinder ∧
    (∫ z, S.scoreDensity q r n z ∂d.cylinder) ≤ C

theorem confinement_mass (n : ℕ) :
    S.confinement q n =ᵐ[d.clock] d.spatialMass (fun z => weightR P z * S.density q n z) := by
  filter_upwards [d.slice_integrable (S.weighted q n)] with t ht
  exact (integral_prod _ ht).symm

theorem score_budget (Z : ScalarRealization H μ) (hr : B.Allows r)
    {M : ℝ} (S : Approximation P μ Z.Q φ L) (hM : S.Estimates Z.density M) :
    S.ScoreBudget Z.density r := by
  obtain ⟨C,K,N,hC,hK,hN,h⟩ := Bounds.joint_scores H hr
  let q := Z.density
  refine ⟨C*M + K*M + (∫ _ : ℝ, N ∂d.clock),fun n => ?_⟩
  let R (z : Cylinder) := weightR P z * S.density q n z
  let G (t : ℝ) := C*S.gradientMass q n t + K*d.spatialMass R t + N
  obtain ⟨hi,hi'⟩ := Model.spatial_mass_integral (hM.integrable n)
  obtain ⟨hj,hj'⟩ := Model.spatial_mass_integral (S.weighted q n)
  have hk := (hi.const_mul C).fun_add (hj.const_mul K)
  have hu : Integrable (fun _ : ℝ => N) d.clock := integrable_const _
  have hg : Integrable G d.clock := hk.fun_add hu
  have he : ∀ᵐ t ∂d.clock, Integrable (Model.slice (S.scoreDensity q r n) t) d.plane ∧
      d.spatialMass (S.scoreDensity q r n) t ≤ G t := by
    filter_upwards [d.slice_integrable (hM.integrable n),S.confinement_mass q n] with t ht hc
    by_cases hw : t ∈ Icc (S.W n).τ d.T
    · have h' := h μ Z φ L S n t hw ht
      change S.confinement Z.density n t = _ at hc
      rw [hc] at h'
      exact h'
    have h₀ : Model.slice (S.scoreDensity q r n) t = 0 := by
      funext z
      simp [Model.slice,scoreDensity,density,Window.joint,hw]
    have h₁ : Model.slice R t = 0 := by
      funext z
      simp only [Model.slice,R,density,Window.joint,hw,ite_false,mul_zero,Pi.zero_apply]
    rw [Model.spatialMass,h₀]
    refine ⟨integrable_zero _ _ _,?_⟩
    simp only [G,Model.spatialMass,h₁,gradientMass,S.gradient_off q n hw,
      Pi.zero_apply,integral_zero,mul_zero,zero_add]
    exact hN.le
  obtain ⟨ha,hb⟩ := Model.spatial_mass_bound (S.scoreDensity_measurable q r n)
    (S.scoreDensity_nonneg q r n) hg he
  refine ⟨ha,hb.trans ?_⟩
  change (∫ t, C*d.spatialMass (S.gradientDensity Z.density n) t +
    K*d.spatialMass (fun z => weightR P z * S.density q n z) t + N ∂d.clock) ≤ _
  rw [integral_add hk hu,integral_add (hi.const_mul C) (hj.const_mul K),
    integral_const_mul C,integral_const_mul K,hi',hj']
  exact add_le_add_left (add_le_add (mul_le_mul_of_nonneg_left (hM.gradients n) hC.le)
    (mul_le_mul_of_nonneg_left (hM.confinement n) hK.le)) _

end Approximation
end
end LSV.Interval
