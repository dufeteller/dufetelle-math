/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketData

/-! Continuity of the drift in the uniform price norm needs only the continuous first two market coordinates. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Θ : Type*} [MetricSpace Θ] {n : ℕ} {a₀ a₁ r B ν rate ξ b : ℝ}
  {a ρ : Θ → ℝ → ℝ}
local notation "U" => BoundedContinuousFunction ℝ ℝ

noncomputable def cirMovingTraceScore (b : ℝ) : U :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => b * cirPriceBandScore 0 x,(contDiff_cirPriceBandScore 0).continuous.const_mul b⟩
    (|b| + |b|) (by
      have h (x : ℝ) : |b * cirPriceBandScore 0 x| ≤ |b| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (by
          simpa only [Real.norm_eq_abs] using norm_cirPriceBandScore_le 0 x)
      intro x y
      change dist (b * cirPriceBandScore 0 x) (b * cirPriceBandScore 0 y) ≤ _
      rw [Real.dist_eq]
      exact (abs_sub ..).trans (add_le_add (h x) (h y)))

theorem exists_cirMovingContinuousDrift (A A' : C(Θ,U))
    (ha : ∀ t x, A t x = a t x) (hd : ∀ t x, A' t x = deriv (a t) x) (b : ℝ) :
    ∃ G : C(Θ,U), ∀ t x, G t x = cirMovingMarketDrift a b t x := by
  refine ⟨(2⁻¹ : ℝ) • (A' + A * ContinuousMap.const Θ (cirMovingTraceScore b) + A),?_⟩
  intro t x
  change (2⁻¹ : ℝ) * (A' t x + A t x * (b * cirPriceBandScore 0 x) + A t x) = _
  rw [ha t x,hd t x,cirMovingMarketDrift,div_eq_inv_mul]

theorem exists_cirMovingContinuousCoordinates [CompactSpace Θ]
    (u : C(Θ,weakMarketSpace (n+1))) :
    ∃ G : C(Θ,U), ∀ t x, G t x = deriv (fun y => weakMarketContinuousJets Θ (n+1) u 0 t y) x := by
  refine ⟨weakMarketContinuousJets Θ (n+1) u (Fin.succ 0),fun t x => ?_⟩
  exact (hasDerivAt_weakMarketContinuousJets Θ (n+1) u t 0 x).deriv.symm

end DufetelleMath.MathematicalFinance
