/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingFrozenField

/-! Brownian coefficients from scalar witnesses on the moving branch. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open scoped NNReal
variable {ν rate T ξ a₀ a₁ r : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  {n : ℕ} {a ρ : Icc (0:ℝ) T → ℝ → ℝ}
  (h : CIRMovingMarketData n a ρ a₀ a₁ r)
local notation "Θ" => Icc (0:ℝ) T
local notation "U" => (Θ × ℝ)
local notation "cl" => clampTimeInterval hT.le
local notation "c" => cirMovingMarketTransport a ρ ν rate ξ
local notation "A[" w "]" => (fun t x => a (cl t) x * (1+w (cl t,x)))
local notation "C[" y "]" => (fun t x => c (cl t) x * (1+y (cl t,x)))
local notation "V[" w "]" => (fun z : ℝ × ℝ => rate/ν * A[w] z.1 z.2)
local notation "Cor" => (fun z : ℝ × ℝ => ρ (cl z.1) z.2)
variable (hs : 2 ≤ n+1)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "Eval[" p "]" => fun tx : U => scalarPriceRepresentative hT.le hs p tx.1 tx.2

include hν hr h in
/-- The calibrated scalar-jet witnesses fix the coefficients of the
Brownian equation without an extra pointwise smallness assumption. -/
theorem cirMovingScalar_frozenField (w y : Z) {η : ℝ} {g m k : U → ℝ}
    (hi : IsCIRIncrementBound hT n w y (cirIncrementJetTolerance η))
    (he : IsCIRRelativeCalibration g m k Eval[w] Eval[y]) :
    IsCIRFrozenField ν rate ξ A[(Eval[w])] C[(Eval[y])] V[(Eval[w])] Cor := by
  refine cirMovingMarket_frozenField (M:=η) hν hr hT h he
    (continuous_scalarPriceRepresentative hT.le hs w) ?_ ?_
  · intro t x
    exact (hasDerivAt_scalarPriceRepresentative hT.le hs w t x).differentiableAt
  · intro t x
    exact (scalarPriceRepresentative_pair_of_tolerance hT.le hs w y (ε:=η) hi t x).2.1

end DufetelleMath.MathematicalFinance
