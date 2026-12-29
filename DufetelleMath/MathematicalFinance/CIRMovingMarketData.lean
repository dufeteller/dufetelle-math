/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketEstimates
import DufetelleMath.MathematicalFinance.CIRMovingScalarSmoothness

/-! Data for a regular reference surface and a fixed correlation. Only the first two spatial orders enter the choice of the time window. -/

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
local notation "D" => cirMovingMarketDrift a b
local notation "c" => cirMovingMarketTransport a ρ ν rate ξ
local notation "w" => cirMovingMarketScore b

structure CIRMovingMarketData (n : ℕ) (a ρ : Θ → ℝ → ℝ) (a₀ a₁ r : ℝ) : Prop where
  positive : 0 < a₀
  gap : r < 1
  bounds : ∀ t x, a₀ ≤ a t x ∧ a t x ≤ a₁
  correlation : ∀ t x, |ρ t x| ≤ r
  varianceJets : Reg[n+2,a]
  correlationJets : Reg[n+1,ρ]

structure CIRMovingMarketBounds (a ρ : Θ → ℝ → ℝ) (b ν rate ξ B : ℝ) : Prop where
  drift : ∀ t x, |cirMovingMarketDrift a b t x| + |deriv (cirMovingMarketDrift a b t) x| ≤ B
  transport : ∀ t x, |cirMovingMarketTransport a ρ ν rate ξ t x| +
    |deriv (cirMovingMarketTransport a ρ ν rate ξ t) x| ≤ B
  score : ∀ j x, |cirMovingMarketScore b j x| ≤ B

variable (h : CIRMovingMarketData n a ρ a₀ a₁ r)

include h in
theorem CIRMovingMarketData.drift (b : ℝ) :
    Reg[n+1,cirMovingMarketDrift a b] :=
  cirMovingMarketDrift_derivatives h.varianceJets b

include h in
theorem CIRMovingMarketData.transport (ν rate ξ : ℝ) :
    Reg[n+1,cirMovingMarketTransport a ρ ν rate ξ] :=
  cirMovingMarketTransport_derivatives (h.varianceJets.of_le (Nat.le_succ (n+1)))
    h.correlationJets h.positive (fun t x => (h.bounds t x).1) ν rate ξ

include h in
theorem CIRMovingMarketData.low : CIRMovingMarketData 0 a ρ a₀ a₁ r :=
  ⟨h.positive,h.gap,h.bounds,h.correlation,h.varianceJets.of_le (by omega),
    h.correlationJets.of_le (by omega)⟩

theorem exists_cirMovingMarketBounds (h₀ : CIRMovingMarketData 0 a ρ a₀ a₁ r)
    (b ν rate ξ : ℝ) :
    ∃ B, 0 ≤ B ∧ CIRMovingMarketBounds a ρ b ν rate ξ B := by
  obtain ⟨M,hM,hD⟩ := (h₀.drift b).boundFirst
  obtain ⟨N,_,hc⟩ := (h₀.transport ν rate ξ).boundFirst
  obtain ⟨C,_,_,hw,_⟩ := hasCIRPriceDerivatives_zero_iff.mp
    (cirMovingMarketScore_derivatives (Θ := Unit) 0 b)
  refine ⟨max (max M N) C,hM.trans ((le_max_left _ _).trans (le_max_left _ _)),?_,?_,?_⟩
  · exact fun t x => (hD 0 t x).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact fun t x => (hc 0 t x).trans ((le_max_right _ _).trans (le_max_left _ _))
  · intro j x
    exact (Real.norm_eq_abs _).symm.trans_le ((hw j () x).trans (le_max_right _ _))

end DufetelleMath.MathematicalFinance
