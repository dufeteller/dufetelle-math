/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingSourceJet

/-! One bound for all four price and covariance coefficients, valid for every time measure after clamping. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {n : ℕ} {a₀ a₁ r ν rate ξ b T : ℝ} (hT : 0 ≤ T)
  {a ρ : Icc (0:ℝ) T → ℝ → ℝ}
local notation "Θ" => Icc (0:ℝ) T
local notation "Reg[" k "," f "]" => HasCIRPriceDerivatives k (fun (_ : ℤ) => (f))
local notation "Jet[" f "]" => cirPointwiseCorrelationJet hT (f)

local notation "B₀" => fun t x => a t x / 2 * Real.sqrt (rate / ν)
local notation "B₁" => fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate / ν)
local notation "C₀" => cirMovingMarketTransport a ρ ν rate ξ
local notation "C₁" => cirMovingMarketCovarianceValue ρ a b ν rate ξ

structure HasCIRMovingSourceJet (τ : Measure ℝ) (ν rate ξ b : ℝ)
    (a ρ : Θ → ℝ → ℝ) (n : ℕ) (M : ℝ) : Prop where
  price : IsCIRBoundedPriceJet τ (Jet[fun t x => a t x / 2 * Real.sqrt (rate/ν)]) (n+1) M
  drift : IsCIRBoundedPriceJet τ (Jet[fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate/ν)]) (n+1) M
  transport : IsCIRBoundedPriceJet τ (Jet[cirMovingMarketTransport a ρ ν rate ξ]) (n+1) M
  covariance : IsCIRBoundedPriceJet τ (Jet[cirMovingMarketCovarianceValue ρ a b ν rate ξ]) (n+1) M

theorem exists_cirMovingSourceJet (h : CIRMovingMarketData (n+1) a ρ a₀ a₁ r) :
    ∃ M, 0 ≤ M ∧ ∀ τ, HasCIRMovingSourceJet hT τ ν rate ξ b a ρ n M := by
  have hc := (h.transport ν rate ξ).of_le (Nat.le_succ (n+1))
  have hd := ((h.drift b).of_le (Nat.le_succ (n+1))).mul_const (Real.sqrt (rate/ν))
  have hp := ((h.varianceJets.of_le (show n+1 ≤ n+1+2 by omega)).div_const 2).mul_const (Real.sqrt (rate/ν))
  have hv := cirMovingMarketCovarianceValue_regular h b ν rate ξ
  obtain ⟨P,hP⟩ := cirMovingPriceJet_of_regular hT hp
  obtain ⟨D,hD⟩ := cirMovingPriceJet_of_regular hT hd
  obtain ⟨C,hC⟩ := cirMovingPriceJet_of_regular hT hc
  obtain ⟨V,hV⟩ := cirMovingPriceJet_of_regular hT hv
  refine ⟨max (max P D) (max C V),?_,fun τ => ⟨(hP τ).enlarge ?_,(hD τ).enlarge ?_,
    (hC τ).enlarge ?_,(hV τ).enlarge ?_⟩⟩
  · exact (hP volume).nonneg.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end DufetelleMath.MathematicalFinance
