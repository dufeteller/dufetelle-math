/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketCoefficients

/-! Uniform price regularity of the stationary drift, transport and score for a variable variance surface. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {Θ : Type*} [MetricSpace Θ] {n : ℕ} {a₀ a₁ r B ν rate ξ b : ℝ}
  {a ρ : Θ → ℝ → ℝ}
local notation "Reg[" k "," f "]" => HasCIRPriceDerivatives k (fun (_ : ℤ) => (f))

theorem cirMovingBandDerivatives (n : ℕ) (j : ℤ → ℝ) :
    HasCIRPriceDerivatives n (fun i (_ : Θ) => cirPriceBandScore (j i)) := by
  obtain ⟨C,hC,h⟩ := exists_norm_iteratedDeriv_cirPriceBandScore_le (n+1)
  exact ⟨C,hC,fun i => cirBoundedPriceDerivatives_of_pointwise _ hC (fun _ => continuous_const)
    (fun k _ _ => (contDiff_cirPriceBandScore (j i)).differentiable_iteratedDeriv k (by simp))
    (fun k hk _ => h k hk (j i))⟩

theorem cirMovingMarketScore_derivatives (n : ℕ) (b : ℝ) :
    HasCIRPriceDerivatives n (fun j (_ : Θ) => cirMovingMarketScore b j) :=
  (cirMovingBandDerivatives n (fun i => (i:ℝ))).sub
    ((cirMovingBandDerivatives n (fun _ => 0)).const_mul b)

theorem cirMovingMarketDrift_derivatives (ha : Reg[n+1,a]) (b : ℝ) :
    Reg[n,cirMovingMarketDrift a b] := by
  have h := ha.of_le (Nat.le_succ n)
  have hw := (cirMovingBandDerivatives (Θ := Θ) n (fun _ => 0)).const_mul b
  exact ((ha.priceDeriv.add (h.mul hw)).add h).div_const 2

theorem cirMovingMarketTransport_derivatives (ha : Reg[n,a]) (hρ : Reg[n,ρ])
    (hp : 0 < a₀) (hl : ∀ t x, a₀ ≤ a t x) (ν rate ξ : ℝ) :
    Reg[n,cirMovingMarketTransport a ρ ν rate ξ] :=
  ((hρ.mul (ha.sqrt hp fun _ => hl)).mul_const ξ).const_mul (Real.sqrt (rate/ν))

end DufetelleMath.MathematicalFinance
