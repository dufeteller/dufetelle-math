/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketData
import DufetelleMath.MathematicalFinance.CIRPointwiseCovarianceJet
import DufetelleMath.MathematicalFinance.CIRPrincipalSourceOperators

/-! Clamped price derivatives of the moving source coefficients. The last derivative needs only the Lipschitz estimate. -/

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

theorem cirMovingPriceJet_of_regular (hf : Reg[n,a]) :
    ∃ B, ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ (Jet[a]) n B := by
  obtain ⟨B,hB,h⟩ := hf
  have H := h 0
  refine ⟨B,fun τ => ⟨hB,?_,ae_of_all _ ?_,ae_of_all _ ?_⟩⟩
  · intro k hk
    refine measurable_uncurry_of_continuous_of_measurable (u := cirPointwiseCorrelationJet hT a k)
      (fun x => (H.continuous k hk x).comp (clampTimeInterval hT).continuous) ?_
    intro t
    have hl : LipschitzWith ⟨B,hB⟩ (iteratedDeriv k (a (clampTimeInterval hT t))) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [dist_eq_norm,Real.dist_eq]
      exact H.lipschitz k hk _ x y
    exact hl.continuous.measurable
  · intro t k hk x
    exact (Real.norm_eq_abs _).symm.trans_le (H.bounded k hk (clampTimeInterval hT t) x)
  · intro t k hk x
    unfold cirPointwiseCorrelationJet
    rw [iteratedDeriv_succ]
    exact (H.differentiable k hk (clampTimeInterval hT t) x).hasDerivAt

noncomputable def cirMovingMarketCovarianceValue (ρ a : Θ → ℝ → ℝ) (b ν rate ξ : ℝ)
    (t : Θ) (x : ℝ) : ℝ :=
  deriv (cirMovingMarketTransport a ρ ν rate ξ t) x +
    cirMovingMarketTransport a ρ ν rate ξ t x * (b * cirPriceBandScore 0 x)

variable (h : CIRMovingMarketData (n+1) a ρ a₀ a₁ r)

include h in
theorem cirMovingMarketCovarianceValue_regular (b ν rate ξ : ℝ) :
    Reg[n+1,cirMovingMarketCovarianceValue ρ a b ν rate ξ] := by
  have hc := h.transport ν rate ξ
  have hw := (cirMovingBandDerivatives («Θ» := Θ) (n+1) (fun _ => 0)).const_mul b
  exact hc.priceDeriv.add ((hc.of_le (Nat.le_succ (n+1))).mul hw)

end DufetelleMath.MathematicalFinance
