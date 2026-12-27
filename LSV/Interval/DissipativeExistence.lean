/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.GradientBudget
import LSV.Interval.LimitEquations

/-!
# Unconditional dissipative approximations on an open interval

The weight works for every initial law. There is a single sequence
of approximations carrying all the bounds. Its strong compactness
is a separate step. The last implication records precisely where
strong convergence would give the interior equation.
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

structure Estimates (C : ℝ) : Prop where
  positive : 0 < C
  energy : ∀ n, ∀ t ∈ Icc (S.W n).τ d.T, S.energy n t + offset P L ≤ C
  confinement : ∀ n, (∫ z, weightR P z * S.density q n z ∂d.cylinder) ≤ C
  integrable : ∀ n, Integrable (S.gradientDensity q n) d.cylinder
  gradients : ∀ n, (∫ z, S.gradientDensity q n z ∂d.cylinder) ≤ C

theorem estimates (he : S.EnergyBalance) (h : S.Dissipative q) :
    ∃ C : ℝ, S.Estimates q C := by
  obtain ⟨C,hC⟩ := S.uniform_budget q he (mul_nonneg (by norm_num) P.C_pos.le)
    (S.rate_of_dissipation q h)
  obtain ⟨K,hK⟩ := S.uniform_gradients q he h
  have hc : C ≤ max 1 (max C K) := (le_max_left _ _).trans (le_max_right _ _)
  have hk : K ≤ max 1 (max C K) := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨_,zero_lt_one.trans_le (le_max_left _ _),fun n t ht => ((hC n).1 t ht).trans hc,
    fun n => (hC n).2.trans hc,fun n => (hK n).1,fun n => (hK n).2.trans hk⟩

end Approximation

theorem calibrated_dissipative_existence (H : Target d) (B : Bounds P D) :
    ∃ L : ℝ, 0 < L ∧ ∀ μ : ProbabilityMeasure (ℝ × ℝ), P.Initial μ →
      ∃ (Z : ScalarRealization H μ) (φ : ℕ → InteriorTest d)
        (S : Approximation P μ Z.Q φ L) (M : ℝ),
        InteriorTest.Core φ ∧ S.EnergyBalance ∧ S.Dissipative Z.density ∧
        S.Estimates Z.density M ∧
        ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop → ∀ p : Cylinder → ℝ, Integrable p d.cylinder →
        Tendsto (fun n => ∫ z, |S.density Z.density (σ n) z - p z| ∂d.cylinder) atTop (𝓝 0) →
        ∃ r C, p =ᵐ[d.cylinder] r ∧ DensityLimit P (fun n => S.density Z.density (σ n)) r ∧
          InteriorEquation P μ Z.Q r C := by
  obtain ⟨L,hL,h⟩ := B.dissipation_rate H
  refine ⟨L,hL,fun μ hμ => ?_⟩
  obtain ⟨Z,φ,hφ,hZ⟩ := calibrated_interior_reduction H B μ hμ
  obtain ⟨S,he,hl⟩ := hZ L hL
  have hd := h μ Z φ S
  obtain ⟨M,hM⟩ := S.estimates Z.density he hd
  exact ⟨Z,φ,S,M,hφ,he,hd,hM,hl _ (mul_nonneg (by norm_num) P.C_pos.le)
    (S.rate_of_dissipation Z.density hd)⟩

end
end LSV.Interval
