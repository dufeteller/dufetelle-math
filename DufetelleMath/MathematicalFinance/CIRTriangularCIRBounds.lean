/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.TriangularHalfHolderComparison

/-! Local comparison bounds for a normalized price variance times the CIR factor. -/

open MeasureTheory Set Filter LSV
open scoped NNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Absorbing the conditional normalization into the price variance leaves
the constant moment one, whose logarithmic derivative vanishes. -/
theorem cirTriangularLocalLogMomentH1 (T : ℝ) :
    TriangularLocalLogMomentH1 T (fun _ => 1) := by
  intro R _
  refine ⟨1, 1, 0, zero_lt_one, MemLp.zero, Eventually.of_forall fun _ => ?_⟩
  refine ⟨fun _ _ => ⟨le_rfl, le_rfl⟩, ?_⟩
  intro x _ y _
  simp

/-- On a compact subdomain of the positive factor line, the second variance
factor is bounded away from zero and is constant in the price coordinate. -/
theorem cirTriangularLocalVarianceCoefficients {T a₀ a₁ La : ℝ} (a : ℝ × ℝ → ℝ)
    (ha₀ : 0 < a₀) (hLa : 0 ≤ La)
    (ha : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc a₀ a₁)
    (haL : ∀ t ∈ Icc 0 T, ∀ x x', |a (t,x)-a (t,x')| ≤ La*|x-x'|) :
    TriangularLocalVarianceCoefficients T (Ioi 0) a (fun z => z.2.2) := by
  intro R hR
  refine ⟨a₀, a₁, R⁻¹, R, La, 0, ha₀, inv_pos.mpr hR, hLa, le_rfl, ?_⟩
  intro t ht x _ x' _ y hy
  have hv := factorDomainCompact_positive_subset hR hy
  exact ⟨ha t ht x, ha t ht x', hv, hv, haL t ht x x', by simp⟩

/-- Squaring the price Lipschitz bound on a strip of diameter twice its
radius gives an integrable constant rate for the correlation modulus. -/
theorem cirTriangularLocalCorrelationModulus {T Lρ : ℝ} (ρ : ℝ × ℝ → ℝ)
    (hρL : ∀ t ∈ Icc 0 T, ∀ x x', |ρ (t,x)-ρ (t,x')| ≤ Lρ*|x-x'|) :
    TriangularLocalCorrelationModulus T (Ioi 0) (fun z => ρ (z.1,z.2.1)) := by
  intro R _
  refine ⟨fun _ => 2*R*Lρ^2, integrable_const _, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro x hx x' hx' y _
  have hb : |x-x'| ≤ 2*R := by
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (abs_le.mpr hx) (abs_le.mpr hx'))
  change (ρ (t,x)-ρ (t,x'))^2 ≤ 2*R*Lρ^2*|x-x'|
  calc
    _ = |ρ (t,x)-ρ (t,x')|^2 := (sq_abs _).symm
    _ ≤ (Lρ*|x-x'|)^2 := pow_le_pow_left₀ (abs_nonneg _) (hρL t (Ioc_subset_Icc_self ht) x x') 2
    _ = |x-x'| * Lρ^2 * |x-x'| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hb (sq_nonneg _)) (abs_nonneg _)

/-- The three local comparison hypotheses with uniform Lipschitz constants
for the price variance and the prescribed correlation. -/
theorem cirTriangularLocalBounds {T a₀ a₁ : ℝ} {La Lρ : ℝ≥0}
    (a ρ : ℝ × ℝ → ℝ) (ha₀ : 0 < a₀)
    (ha : ∀ t ∈ Icc 0 T, ∀ x, a (t,x) ∈ Icc a₀ a₁)
    (haL : ∀ t ∈ Icc 0 T, LipschitzWith La (fun x => a (t,x)))
    (hρL : ∀ t ∈ Icc 0 T, LipschitzWith Lρ (fun x => ρ (t,x))) :
    TriangularLocalLogMomentH1 T (fun _ => 1) ∧
    TriangularLocalVarianceCoefficients T (Ioi 0) a (fun z => z.2.2) ∧
    TriangularLocalCorrelationModulus T (Ioi 0) (fun z => ρ (z.1,z.2.1)) := by
  refine ⟨cirTriangularLocalLogMomentH1 T,
    cirTriangularLocalVarianceCoefficients a ha₀ La.coe_nonneg ha ?_,
    cirTriangularLocalCorrelationModulus (Lρ := Lρ) ρ ?_⟩
  · intro t ht x x'
    simpa only [Real.dist_eq] using (haL t ht).dist_le_mul x x'
  · intro t ht x x'
    simpa only [Real.dist_eq] using (hρL t ht).dist_le_mul x x'

end DufetelleMath.MathematicalFinance
