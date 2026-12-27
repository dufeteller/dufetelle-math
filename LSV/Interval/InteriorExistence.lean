/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.SliceVariation

/-!
# Interior existence with exact calibration on an open interval

Every conclusion refers to the same sequence, the same joint curve
and the same Borel density. No rate inequality or compactness hypothesis
is supplied. This is the Eulerian step. Extension across the boundary,
regularity of the limiting roots and stochastic realization are distinct.
-/

open MeasureTheory Set Real Filter
open scoped Topology
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model} {P : Potential d} {D : Directions d} {H : Target d}
  {μ : ProbabilityMeasure (ℝ × ℝ)} {φ : ℕ → InteriorTest d} {L : ℝ}

theorem Approximation.strong_subsequence (Z : ScalarRealization H μ)
    (S : Approximation P μ Z.Q φ L) (B : Bounds P D) (hφ : InteriorTest.Core φ)
    (hμ : d.Lives μ) {M : ℝ} (hM : S.Estimates Z.density M) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ p : Cylinder → ℝ, Integrable p d.cylinder ∧
      Tendsto (fun n => ∫ z, |S.density Z.density (σ n) z - p z| ∂d.cylinder) atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := B.some_exponent
  have hs := S.score_budget Z hr hM
  have hv := S.variation_of_scores Z hr.1 hs
  exact S.strong_of_smoothing Z.density B H hφ Z.equation.1.continuousOn hμ hM
    (S.smoothing_of_variation Z.density hv)

/-- A single strong limit with the whole open range of uniform score
estimates on its approximants. -/
theorem calibrated_interior_existence (H : Target d) (B : Bounds P D)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (hμ : P.Initial μ) :
    ∃ (L : ℝ) (Z : ScalarRealization H μ) (φ : ℕ → InteriorTest d)
      (S : Approximation P μ Z.Q φ L) (M : ℝ) (σ : ℕ → ℕ)
      (p : Cylinder → ℝ) (C : ℝ → ProbabilityMeasure (ℝ × ℝ)),
      0 < L ∧ InteriorTest.Core φ ∧ S.EnergyBalance ∧ S.Dissipative Z.density ∧
      S.Estimates Z.density M ∧ (∀ r : ℝ, B.Allows r → S.ScoreBudget Z.density r) ∧
      StrictMono σ ∧ DensityLimit P (fun n => S.density Z.density (σ n)) p ∧
      InteriorEquation P μ Z.Q p C := by
  obtain ⟨L,hL,h⟩ := calibrated_dissipative_existence H B
  obtain ⟨Z,φ,S,M,hφ,he,hd,hM,hl⟩ := h μ hμ
  obtain ⟨σ,hσ,p,hi,hp⟩ := S.strong_subsequence Z B hφ hμ.1 hM
  obtain ⟨u,C,_,hu,hC⟩ := hl σ hσ.tendsto_atTop p hi hp
  exact ⟨L,Z,φ,S,M,σ,u,C,hL,hφ,he,hd,hM,fun _ hr => S.score_budget Z hr hM,hσ,hu,hC⟩

end
end LSV.Interval
