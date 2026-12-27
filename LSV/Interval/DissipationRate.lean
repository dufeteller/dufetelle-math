/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.WindowEstimate

/-!
# Choosing the weight before constructing the approximations

The constants in the entropy estimate and in the scalar source bound
are fixed first. A single positive weight then works for all initial
laws, all test systems and all ranks. We retain the full nonnegative
dissipation term in addition to the rate inequality used by Gronwall.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → InteriorTest d} {L : ℝ}
  {Q : ℝ → ProbabilityMeasure ℝ}

namespace Approximation
variable (S : Approximation P μ Q φ L) (q : PriceDensity d.T Q)

def gradientDensity (n : ℕ) (z : Cylinder) :=
  z.1.1^2 * (S.density q n z * (S.W n).gradientCost (prefixTests φ n) (S.θ n) z)

theorem gradient_measurable (n : ℕ) : Measurable (S.gradientDensity q n) :=
  ((measurable_fst.comp measurable_fst).pow_const (2 : ℕ)).mul
    ((S.measurable q n).mul ((S.W n).gradientCost_measurable _ (S.continuous n)))

theorem gradient_nonneg (n : ℕ) (z : Cylinder) : 0 ≤ S.gradientDensity q n z :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (S.nonnegative q _ _)
    ((S.W n).gradientCost_nonneg _ _ _))

def gradientMass (n : ℕ) (s : ℝ) :=
  ∫ z, Model.slice (S.gradientDensity q n) s z ∂d.plane

theorem gradientMass_nonneg (n : ℕ) (s : ℝ) : 0 ≤ S.gradientMass q n s :=
  integral_nonneg fun _ => S.gradient_nonneg q _ _

def Dissipative : Prop :=
  ∀ n, ∀ᵐ t ∂volume.restrict (Icc (S.W n).τ d.T),
    Integrable (Model.slice (S.gradientDensity q n) t) d.plane ∧
    S.energyRate n t + S.confinement q n t + d.margin/2 * S.gradientMass q n t ≤
      2*P.C * (S.energy n t + offset P L)

theorem rate_of_dissipation (h : S.Dissipative q) : S.RateBound q (2*P.C) := by
  intro n
  filter_upwards [h n] with t ht
  exact (le_add_of_nonneg_right
    (mul_nonneg (half_pos d.margin_pos).le (S.gradientMass_nonneg q n t))).trans ht.2

theorem mean_cost_bound (n : ℕ) (t : ℝ) :
    (S.W n).L * P.C * (∫ x, (S.W n).meanCost (S.θ n) t x ∂(Q t : Measure ℝ)) ≤
      2*P.C * (S.energy n t + offset P L) := by
  have he := (S.W n).lower (S.θ n) (S.continuous n) t (penalty n) (Q t)
  have hn := mul_nonneg (half_pos (penalty_pos n)).le
    (Finset.sum_nonneg (s := Finset.univ) fun i _ => sq_nonneg (S.θ n t i))
  have hh := (le_add_of_nonneg_right hn).trans he
  rw [S.weight n] at hh ⊢
  unfold energy
  linarith only [mul_le_mul_of_nonneg_left hh P.C_pos.le]

end Approximation

theorem Bounds.dissipation_rate (B : Bounds P D) (H : Target d) :
    ∃ L : ℝ, 0 < L ∧ ∀ (μ : ProbabilityMeasure (ℝ × ℝ)) (Z : ScalarRealization H μ)
      (φ : ℕ → InteriorTest d) (S : Approximation P μ Z.Q φ L), S.Dissipative Z.density := by
  obtain ⟨C,K,hC,hK,h⟩ := B.window_estimate H
  obtain ⟨N,hN,hs⟩ := B.joint_source H
  let L := C*N + K + 1
  refine ⟨L,by unfold L; positivity,?_⟩
  intro μ Z φ S n
  let W := S.W n
  let θ := S.θ n
  let q := Z.density
  have ht : Icc W.τ d.T ⊆ Icc 0 d.T := Icc_subset_Icc_left W.hτ.1.le
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae_restrict_of_subset ht (B.regular_times H)] with t h₁ h₂
  obtain ⟨hi,hb⟩ := hs μ Z φ L S n t h₁
  obtain ⟨hg,he⟩ := h μ Z _ W (prefixTests φ n) (S.tests n) θ (S.continuous n) t h₁ h₂ hi
  refine ⟨hg.const_mul (t^2),?_⟩
  have hw : W.L = C*N + K + 1 := S.weight n
  have hu := S.mean_cost_bound n t
  have hr : (∫ x, W.costR θ t x ∂(Z.Q t : Measure ℝ)) = S.confinement q n t :=
    S.costR_eq q n h₁
  rw [hr] at he
  have hg' : S.gradientMass q n t = t^2 * ∫ z, Model.slice (W.joint q θ) t z *
      Model.slice (W.gradientCost (prefixTests φ n) θ) t z ∂d.plane :=
    integral_const_mul (μ := d.plane) (t^2) (fun z => Model.slice (W.joint q θ) t z *
      Model.slice (W.gradientCost (prefixTests φ n) θ) t z)
  rw [hg']
  have hh := mul_le_mul_of_nonneg_left hb hC.le
  change W.L * P.C * (∫ x, W.meanCost θ t x ∂(Z.Q t : Measure ℝ)) ≤ _ at hu
  rw [hw] at he hu
  dsimp only [W,θ,q,Approximation.energyRate,Approximation.density] at *
  linarith only [he,hu,hh]

end
end LSV.Interval
