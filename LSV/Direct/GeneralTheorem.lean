/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.SequenceExistence
import LSV.Direct.Regularity
import LSV.Direct.Planar
import LSV.Interval.GeneralTheorem

/-!
# A second proof of calibrated weak existence on an open factor interval

Use moment equations with the joint initial data at zero. Identify all
ambient generator tests directly, before stochastic superposition. The
density and both spatial derivative conclusions use the same subsequence.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval.Direct
noncomputable section

open Clock
variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d}
  {φ : ℕ → PlaneTest d} {L : ℝ} {p : Cylinder → ℝ}

theorem planar_action (f : PlaneTest d) (p : Cylinder → ℝ) :
    d.planar p f.φ = f.action p := by
  funext w
  unfold Model.planar PlaneTest.action
  rw [sub_eq_add_neg,neg_mul]
  rfl

theorem limit_equations (Z : ScalarRealization A μ) (B : Bounds P D) (hμ : P.Initial μ)
    (J : PlaneTest.Complete φ) (S : PlaneSequence P μ Z.Q φ L)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (H : DensityLimit P (fun n => S.density Z.density (σ n)) p)
    {M : ℝ} (hM : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t ≤ M)
    (hp : Measurable p) (h₀ : ∀ z, 0 ≤ p z) (ho : ∀ z, point z ∉ d.domain → p z = 0) :
    ∃ C, InteriorEquation P μ Z.Q p C ∧ PlanarEquation d μ p C := by
  obtain ⟨C,hC,hC₀,hl,hcal,hlaw,hf⟩ :=
    S.recover Z.density B A hσ H hM J.core Z.equation.1.continuousOn Z.initial hμ.1 hp h₀
  have hall (f : PlaneTest d) :
      Integrable (f.action p) (d.occupation p) ∧
      IntegrableOn (sliceAverage C (f.action p)) (Icc 0 d.T) ∧
      ∀ t ∈ Icc 0 d.T, f.value (C t) = f.value μ + ∫ s in Ioc 0 t, sliceAverage C (f.action p) s := by
    have ha := H.plane_action_integrable B A hp h₀ f
    obtain ⟨_,hi,he⟩ := d.disintegrate hp h₀ hlaw (f.action_measurable hp) ha
    refine ⟨ha,hi,fun t ht => ?_⟩
    rw [he t ht]
    exact J.core.extend H B A hp h₀ μ (C t) ht (hf t ht) f
  refine ⟨C,⟨hC,hC₀,fun t _ => hl t,hcal,hp,h₀,ho,hlaw,H.occupation_R hp h₀,
    H.characteristics B A hp h₀,⟨d.denom_measurable hp,d.denom_positive p⟩,
    H.law_moment B hp h₀ hlaw,fun f => hall f.ambient⟩,?_⟩
  intro f
  let g : PlaneTest d := ⟨f⟩
  rw [show d.planar p f = g.action p from planar_action g p]
  obtain ⟨hi,hj,he⟩ := hall g
  refine ⟨hi,hj,fun t ht => ?_⟩
  exact sub_eq_iff_eq_add'.mpr (he t ht)

/-- A single planar solution with all the weighted regularity estimates.
The interior equation is obtained by restricting the set of tests. -/
theorem planar_existence (A : Target d) (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    ∃ (Z : ScalarRealization A μ) (p : Cylinder → ℝ)
      (C : ℝ → ProbabilityMeasure (ℝ × ℝ)),
      InteriorEquation P μ Z.Q p C ∧ PlanarEquation d μ p C ∧
      IsFiniteMeasure (d.occupation p) ∧
      d.occupation p = d.ambient.withDensity (fun w => ENNReal.ofReal (d.extended p w)) ∧
      (∀ᵐ t ∂d.clock, (C t : Measure (ℝ × ℝ)) = volume.withDensity
        (fun z => ENNReal.ofReal (d.extended p (t,z)))) ∧
      ∀ δ : ℝ, 0 < δ → ∀ r : ℝ, B.Allows r → Sobolev d (d.extended p) δ r := by
  obtain ⟨Z⟩ := A.realization μ hμ.scalar_exp
  obtain ⟨L,hL,hd⟩ := B.plane_dissipation A
  obtain ⟨φ,⟨J⟩⟩ := PlaneTest.complete_family d
  obtain ⟨S,he,hg⟩ := sequence B Z hμ φ hL hd
  obtain ⟨M,hM⟩ := S.estimates Z.density he hg
  obtain ⟨r,hr⟩ := B.some_exponent
  have hv := S.variation_of_scores Z hr.1 (S.score_budget Z hr hM)
  obtain ⟨σ,hσ,p,hi,hs⟩ := S.strong_of_smoothing Z.density B A J
    Z.equation.1.continuousOn hμ.1 hM (S.smoothing_of_variation Z.density hv)
  obtain ⟨H,K,hK⟩ := S.limit_of_strong Z.density he (mul_nonneg (by norm_num) P.C_pos.le)
    (S.rate_of_dissipation Z.density hg) σ p hi hs
  obtain ⟨u,hu,h₀,ho,_,H'⟩ := H.representative
  obtain ⟨C,hc,hp⟩ := limit_equations Z B hμ J S hσ.tendsto_atTop H' hK hu h₀ ho
  exact ⟨Z,u,C,hc,hp,H'.finite_occupation,d.occupation_extended hu,
    hc.density.mono fun t ht => ht.trans (d.sliceLaw_extended u t),
    fun _ hδ _ ha => S.plane_sobolev Z ha.1 hδ (S.score_budget Z ha hM) hσ H' hc⟩

/-- Weak existence and exact calibration by the ambient moment method. -/
theorem calibrated_weak_existence (A : Target d) (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    Nonempty (CalibratedSolution A B μ) := by
  obtain ⟨Z,p,C,h,he,hi,ho,hs,hr⟩ := planar_existence A B μ hμ
  obtain ⟨L,H,hn⟩ := h.superposition A he hμ
  obtain ⟨S⟩ := H.sde A hμ
  refine ⟨⟨Z,L,p,h.measurable,h.nonnegative,?_,S,hn,H.coefficients,h.denominator,H.exact_moment,
    H.projected,H.true_price hμ,H.occupation.trans ho,?_,hr⟩⟩
  · rw [H.marginal]
    exact congrArg (fun ν : ProbabilityMeasure (ℝ × ℝ) => (ν : Measure (ℝ × ℝ))) h.initial
  filter_upwards [hs] with r h'
  intro ht
  exact (H.marginal ⟨r,ht⟩).trans h'

end
end LSV.Interval.Direct
