/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Direct.Averaged

/-!
# A single choice of the weight before solving the moment equations

Both bounds below hold along arbitrary continuous parameter paths.
This order is essential for the continuation argument.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {ι : Type} [Fintype ι]
  {μ : ProbabilityMeasure (ℝ × ℝ)} {A : Target d} {ε : ℝ}
theorem Bounds.plane_source (B : Bounds P D) (A : Target d) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : ProbabilityMeasure (ℝ × ℝ), ∀ Z : ScalarRealization A μ,
      ∀ (ι : Type) [Fintype ι] (W : Window P ι) (θ : ℝ → ι → ℝ), Continuous θ →
      ∀ t ∈ Icc W.τ d.T,
      Integrable (fun z => Model.slice (W.joint Z.density θ) t z *
        W.source Z.density θ t z) d.plane ∧
      (∫ z, Model.slice (W.joint Z.density θ) t z * W.source Z.density θ t z
        ∂d.plane) ≤ C * (∫ x, W.costR θ t x ∂(Z.Q t : Measure ℝ)) := by
  let s := Real.conjExponent B.h
  have hh : B.h.HolderConjugate s := Real.HolderConjugate.conjExponent B.one_lt
  have hs : 1 < 2*s := by linarith [hh.symm.lt]
  obtain ⟨K,hK,h⟩ := B.fibre_source hh
  obtain ⟨C,hC,hc⟩ := A.weighted_scores hs
  have hT := d.T_pos
  refine ⟨K + (d.T^(2*s) + C),by positivity,fun μ Z ι _ W θ hcθ t ht => ?_⟩
  let g := W.source Z.density θ t
  let a := fun x => d.T^(2*s) + |t * Z.density.score (t,x)|^(2*s)
  have ht' : t ∈ Icc 0 d.T := ⟨W.hτ.1.le.trans ht.1,ht.2⟩
  obtain ⟨hi,hb⟩ := hc μ Z t (W.live ht)
  have ha : Integrable a (Z.Q t : Measure ℝ) := (integrable_const _).add hi
  have hu (x : ℝ) :
      Integrable (fun y => g (x,y)) (W.state θ (t,x)).law ∧
      W.conditional θ t g x ≤ K * W.costR θ t x + a x := by
    let f := W.state θ (t,x)
    have he : f.t = t := W.time_eq ht
    have hr := f.integrable_R
    rw [he] at hr
    exact h t ht' x (Z.density.score (t,x)) f.law inferInstance f.supported hr
  obtain ⟨hj,he⟩ := W.transfer hcθ ht Z.density
    (W.source_measurable Z.density hcθ ht)
    (W.source_nonnegative B Z.density _ ht) (fun x => (hu x).1) ha
    (k := K) (fun x => (hu x).2)
  have hl : 1 ≤ (∫ x, W.costR θ t x ∂(Z.Q t : Measure ℝ)) := by
    have h' := integral_mono (integrable_const 1)
      (W.costR_integrable hcθ ht (Z.Q t)) (W.costR_lower ht θ)
    rwa [integral_const,probReal_univ,one_smul] at h'
  refine ⟨hj,he.trans ?_⟩
  rw [add_mul]
  apply add_le_add_right
  unfold a
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  exact (add_le_add_right hb _).trans (le_mul_of_one_le_right (by positivity) hl)

def Direct.Dissipates (P : Potential d) (A : Target d) (L : ℝ) : Prop :=
  ∀ (μ : ProbabilityMeasure (ℝ × ℝ)) (Z : ScalarRealization A μ)
    (ι : Type) [Fintype ι] (W : Window P ι) (φ : ι → PlaneTest d),
    W.test = (fun i => (φ i).bounded) → W.L = L →
    ∀ θ : ℝ → ι → ℝ, Continuous θ → ∀ ε > 0,
    ∀ᵐ t ∂volume.restrict (Icc W.τ d.T),
      let p := Model.slice (W.joint Z.density θ) t
      let g := Model.slice (W.plane_gradientCost φ θ) t
      Integrable (fun z => p z * g z) d.plane ∧
      W.planePower Z.Q φ (W.frozenRate Z.Q) t (θ t) +
        (∫ x, W.costR θ t x ∂(Z.Q t : Measure ℝ)) +
        d.margin/2 * t^2 * (∫ z, p z * g z ∂d.plane) ≤
        2*P.C * ((W.family t).energy (Z.Q t) ε (θ t) + offset P L)

theorem Bounds.plane_dissipation (B : Bounds P D) (A : Target d) :
    ∃ L : ℝ, 0 < L ∧ Direct.Dissipates P A L := by
  obtain ⟨C,K,hC,hK,h⟩ := B.plane_window_estimate A
  obtain ⟨N,hN,hs⟩ := B.plane_source A
  refine ⟨C*N + K + 1,by positivity,?_⟩
  intro μ Z ι _ W φ hφ hw θ hc ε hε
  have ht : Icc W.τ d.T ⊆ Icc 0 d.T := Icc_subset_Icc_left W.hτ.1.le
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset ht (B.regular_times A)] with t h₁ h₂
  obtain ⟨hi,hb⟩ := hs μ Z ι W θ hc t h₁
  obtain ⟨hg,he⟩ := h μ Z ι W φ hφ θ hc t h₁ h₂ hi
  refine ⟨hg,?_⟩
  have hl := W.lower θ hc t ε (Z.Q t)
  have hn := mul_nonneg (half_pos hε).le
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (θ t i))
  have hu := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hn).trans hl) P.C_pos.le
  have hh := mul_le_mul_of_nonneg_left hb hC.le
  rw [hw] at he hu
  linarith only [he,hu,hh]

theorem Direct.Dissipates.bound {L : ℝ} (hd : Dissipates P A L)
    (Z : ScalarRealization A μ) (W : Window P ι) (φ : ι → PlaneTest d)
    (hφ : W.test = fun i => (φ i).bounded) (hw : W.L = L)
    {θ : ℝ → ι → ℝ} (hc : Continuous θ) (hε : 0 < ε) :
    ∀ᵐ t ∂volume.restrict (Icc W.τ d.T),
      W.planePower Z.Q φ (W.frozenRate Z.Q) t (θ t) ≤
        2*P.C * ((W.family t).energy (Z.Q t) ε (θ t) + offset P L) := by
  filter_upwards [hd μ Z ι W φ hφ hw θ hc ε hε,ae_restrict_mem measurableSet_Icc] with t h ht
  have hn : 0 ≤ ∫ x, W.costR θ t x ∂(Z.Q t : Measure ℝ) :=
    integral_nonneg fun x => zero_le_one.trans (W.costR_lower ht θ x)
  refine (le_add_of_nonneg_right hn).trans ((le_add_of_nonneg_right ?_).trans h.2)
  exact mul_nonneg (mul_nonneg (half_pos d.margin_pos).le (sq_nonneg _))
    (integral_nonneg fun z => mul_nonneg (W.joint_nonneg _ _ _) (W.plane_gradientCost_nonneg _ _ _))

end
end LSV.Interval
