/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCenterFlux
import DufetelleMath.MathematicalFinance.CIRMovingSourceCoefficients
import DufetelleMath.MathematicalFinance.CIRMovingMarketPaths

/-! Match the four market coefficient jets with the moving physical currents in every price band. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {n : ℕ} {a₀ a₁ r B ν rate ξ b T M : ℝ} (hT : 0 ≤ T)
  {a ρ : Icc (0:ℝ) T → ℝ → ℝ}
  (h : CIRMovingMarketData n a ρ a₀ a₁ r)
  (hb : CIRMovingMarketBounds a ρ b ν rate ξ B)
local notation "Θ" => Icc (0:ℝ) T
local notation "Jet[" f "]" => cirPointwiseCorrelationJet hT (f)
local notation "B₀" => fun t x => a t x / 2 * Real.sqrt (rate / ν)
local notation "B₁" => fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate / ν)
local notation "C₀" => cirMovingMarketTransport a ρ ν rate ξ
local notation "C₁" => cirMovingMarketCovarianceValue ρ a b ν rate ξ
local notation "q" => fun x => b * cirPriceBandScore 0 x

private theorem measurable_zero {τ : Measure ℝ} {f : ℕ → ℝ → ℝ → ℝ}
    (hf : IsCIRBoundedPriceJet τ f n M) (t : ℝ) : Measurable (f 0 t) :=
  (hf.measurable 0 (Nat.zero_le n)).comp (measurable_const.prodMk measurable_id)

/-- The four coefficient jets of the physical market match the fixed-date fluxes. -/
theorem cirMovingMarket_fluxPath {τ : Measure ℝ} {m : ℕ}
    (hj : HasCIRMovingSourceJet hT τ ν rate ξ b a ρ m M) (j : ℤ) :
    HasCIRMovingFluxPath hT ν rate h.surface (h.drifts hb j) q Jet[B₀] Jet[B₁] Jet[C₀] Jet[C₁] := by
  refine ⟨measurable_zero hj.price,measurable_zero hj.drift,measurable_zero hj.transport,
    measurable_zero hj.covariance,fun t => ?_⟩
  constructor <;> intro x <;> rw [cirPointwiseCorrelationJet,iteratedDeriv_zero] <;> rfl

end DufetelleMath.MathematicalFinance
