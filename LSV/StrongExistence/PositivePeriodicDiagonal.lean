/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PositiveApproximationMomentConvergence
import LSV.StrongExistence.PeriodicScalarStripLower
import LSV.StrongExistence.PeriodicScalarPriceData
import LSV.StrongExistence.SelectedApproximationDiagonal
import LSV.PositiveFactor.Scaffold.PrimitiveWeakDerivatives
import Foundations.MeasureTheory.MarginalConvergence

/-! The two levels of the positive-profile extraction can use the
same inner indices for density, variance flux and eventual estimates. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LSV.PositiveFactor.Scaffold

open LSV.Heston LSV.HestonPreparation

variable {A : LocalVariance} {P : PositiveParameters}

theorem PositiveInput.periodic_price_marginal_uniform_tail
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    (δ R : ℝ) (hδ : 0 < δ) (hR : 0 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ n : ℕ,
      ∀ᵐ t ∂volume.restrict (Ioc δ A.T), ∀ᵐ x ∂volume.restrict (Icc (-R) R),
        c ≤ wholeSpaceFactorIntegral ((F.coefficients n).periodicEntropyFamilyDensity A.T_pos
          1 (by norm_num) (clippedInitialLaw μ n) k) (t,x) := by
  obtain ⟨c,hc,hL⟩ := (F.coefficients 0).scalarClassicalDensity_centered_strip_lower A.T_pos
    1 (by norm_num) (clippedInitialLaw μ 0) A.D A.DD A.K A.K_nonneg
    A.measurable_D A.measurable_DD A.derivative_bounds A.weak A.continuous_a δ R hδ hR
  have hlarge : ∀ᶠ k in atTop, R ≤ driftTorusRadius k := by
    obtain ⟨N,hN⟩ := exists_nat_ge R
    exact (eventually_ge_atTop N).mono (fun k hk =>
      hN.trans ((Nat.cast_le.mpr hk).trans (by unfold driftTorusRadius; linarith)))
  refine ⟨c,hc,?_⟩
  filter_upwards [hL,hlarge] with k hk hkR
  intro n
  apply (F.coefficients n).periodicEntropyFamily_marginal_lower_of_scalar
    A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) k hδ hkR
  intro t ht x hx
  rw [F.periodicScalarPriceDensity_common μ I n k]
  exact hk t ht x hx

/-- Both L¹ convergences along the positive weak law survive a diagonal
selection from the exact inner subsequences. The additional condition
can consist of the intersection of several eventual energy, moment
and scalar marginal estimates at a fixed strip. -/
theorem PositiveInput.exists_periodic_diagonal_of_tails
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (I : PositiveInitialData P μ)
    {q : Icc 0 A.T → ProbabilityMeasure ℝ} (C : PrimitiveCommon F μ I q)
    (W : ℕ → ℕ → Prop) (hW : ∀ n, ∀ᶠ j in atTop, W n j) :
    let a := C.index
    let d := F.coefficients
    let k := fun n j => ((F.selected μ I F.sourceDerivatives n).curve).subsequence j
    let p := fun n j => (d n).periodicEntropyFamilyDensity A.T_pos 1 (by norm_num)
      (clippedInitialLaw μ n) (k n j)
    let v := fun n j w => originalVarianceApproximation A.T (k n j) (d n).ell w * p n j w
    ∃ s : ℕ → ℕ, (∀ n, n ≤ s n ∧ W (a n) (s n)) ∧
      FluxConvergesL1 A.T (fun n => p (a n) (s n)) C.density ∧
      FluxConvergesL1 A.T (fun n => v (a n) (s n)) (fun w => Real.exp (F.logV w)*C.density w) := by
  intro a d k p v
  let Q := fun n => (F.selected μ I F.sourceDerivatives n).curve
  let m := (compactTimeMeasure A.T).prod (volume : Measure (ℝ × ℝ))
  have hp (n j : ℕ) : Integrable (p n j) m :=
    (d n).periodicEntropyFamilyDensity_integrable A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) (k n j)
  have hV (n : ℕ) :
      FluxConvergesL1 A.T (v n) (fun w => Real.exp (F.logV w)*(Q n).density w) := by
    have hh := (d n).periodicEntropyFamily_weighted_products_tendsto A.T_pos 1 (by norm_num)
      (clippedInitialLaw μ n) (positive_clipped_gaussian μ I.factor_pos n)
      (Q n).subsequence (Q n).strictMono (Q n).density (Q n).integrable (Q n).strong_density 0 1
    let u := fun j w => (d n).centeredPrimitiveWeight 0 (k n j) w * p n j w
    have hu (j : ℕ) : u j = v n j := by
      funext w
      exact congrArg (fun t : ℝ => t * p n j w)
        ((d n).centeredPrimitiveWeight_identification (k n j) w).1
    have hI : ∀ j, Integrable (u j) m := by
      intro j
      have h := hh.2.1 j
      simp only [pow_one] at h
      exact h
    have hL : Tendsto (fun j => ∫ w, |u j w-Real.exp (F.logV w)*(Q n).density w| ∂m)
        atTop (𝓝 0) := by
      have h := hh.2.2
      simp only [pow_one] at h
      exact h
    have h := hh.1
    simp only [pow_one] at h
    exact ⟨h,fun j => hu j ▸ hI j,
      by simpa only [hu] using hL⟩
  have hP₀ := F.primitive_density_L1 μ I C
  have hV₀ := F.primitive_variance_flux μ I C
  obtain ⟨s,hs,hps,hvs⟩ := exists_L1_diagonal_with_tails m
    (fun n => p (a n)) (fun n => v (a n)) (fun n => (Q (a n)).density)
    (fun n w => Real.exp (F.logV w)*(Q (a n)).density w) C.density
    (fun w => Real.exp (F.logV w)*C.density w)
    (fun n => hp (a n)) (fun n => (hV (a n)).approximants_integrable)
    (fun n => (Q (a n)).integrable) (fun n => (hV (a n)).integrable)
    C.integrable hV₀.integrable (fun n => (Q (a n)).strong_density)
    (fun n => (hV (a n)).tendsto) hP₀.tendsto hV₀.tendsto
    (fun n => W (a n)) (fun n => hW (a n))
  exact ⟨s,hs,⟨C.integrable,fun n => hp (a n) (s n),hps⟩,
    ⟨hV₀.integrable,fun n => (hV (a n)).approximants_integrable (s n),hvs⟩⟩

end LSV.PositiveFactor.Scaffold
