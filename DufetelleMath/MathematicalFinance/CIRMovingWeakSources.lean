/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingWeakMarketInverse
import DufetelleMath.MathematicalFinance.CIRMovingSourceInterval

/-! Uniform source bounds for every initial restriction of a weak reference surface. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {n : ℕ} {a₀ a₁ r ν rate ξ b T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (u : CIRWeakMarket T (n+2)) (ρ : Icc (0:ℝ) T → ℝ → ℝ)
local notation "Θ" => Icc (0:ℝ) T
local notation "A" => weakMarketContinuousJets Θ (n+3) u 0
local notation "a" => fun (t : Θ) (x : ℝ) => cirWeakMarketValue u (t,x)

theorem cirMovingSourceData_of_weakMarket
    (hp : 0 < a₀) (hg : r < 1)
    (hu : ∀ t x, a₀ ≤ cirWeakMarketValue u (t,x) ∧ cirWeakMarketValue u (t,x) ≤ a₁)
    (hρ : ∀ t x, |ρ t x| ≤ r) (ht : ∀ x, Continuous (fun t => ρ t x))
    {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ k < n+4, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hB : ∀ k ≤ n+4, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    CIRMovingMarketData (n+1) a ρ a₀ a₁ r := by
  refine ⟨hp,hg,hu,hρ,hasCIRPriceDerivatives_of_weakMarket u,?_⟩
  have H : HasCIRPriceDerivatives (n+3) (fun (_ : ℤ) => ρ) :=
    ⟨M,hM,fun _ => cirBoundedPriceDerivatives_of_pointwise ρ hM ht hd hB⟩
  exact H.of_le (by omega)

theorem cirMovingSourceJet_of_weakMarket (hT : 0 ≤ T)
    (hp : 0 < a₀) (hg : r < 1)
    (hu : ∀ t x, a₀ ≤ cirWeakMarketValue u (t,x) ∧ cirWeakMarketValue u (t,x) ≤ a₁)
    (hρ : ∀ t x, |ρ t x| ≤ r) (ht : ∀ x, Continuous (fun t => ρ t x))
    {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ k < n+4, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hB : ∀ k ≤ n+4, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    ∃ B, 0 ≤ B ∧ ∀ t : Θ, ∀ τ, HasCIRMovingSourceJet t.2.1 τ ν rate ξ b
      ((a) ∘ cirMovingInitialInclusion t) (ρ ∘ cirMovingInitialInclusion t) n B := by
  have H := cirMovingSourceData_of_weakMarket u ρ hp hg hu hρ ht hM hd hB
  obtain ⟨B,h₀,h⟩ := exists_cirMovingSourceJet (ν := ν) (rate := rate) (ξ := ξ) (b := b) hT H
  exact ⟨B,h₀,HasCIRMovingSourceJet.initial h⟩

end DufetelleMath.MathematicalFinance
