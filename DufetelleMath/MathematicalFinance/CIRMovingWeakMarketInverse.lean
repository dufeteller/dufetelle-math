/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMarketDuration
import DufetelleMath.MathematicalFinance.CIRWeakMarketDomain

/-! The higher inverse for a weak reference surface, without small variance or norm continuity in time of the correlation. -/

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

theorem cirMovingMarketData_of_weakMarket
    (hp : 0 < a₀) (hg : r < 1)
    (hu : ∀ t x, a₀ ≤ cirWeakMarketValue u (t,x) ∧ cirWeakMarketValue u (t,x) ≤ a₁)
    (hρ : ∀ t x, |ρ t x| ≤ r) (ht : ∀ x, Continuous (fun t => ρ t x))
    {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ k < n+4, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hB : ∀ k ≤ n+4, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    CIRMovingMarketData n a ρ a₀ a₁ r := by
  refine ⟨hp,hg,hu,hρ,(hasCIRPriceDerivatives_of_weakMarket u).of_le (Nat.le_succ (n+2)),?_⟩
  have H : HasCIRPriceDerivatives (n+3) (fun (_ : ℤ) => ρ) :=
    ⟨M,hM,fun _ => cirBoundedPriceDerivatives_of_pointwise ρ hM ht hd hB⟩
  exact H.of_le (by omega)

include hν hr in
theorem cirMovingMarketTransport_eq {θ : ℝ} (hθ : θ = ν / rate)
    (t : Θ) (x : ℝ) :
    cirMovingMarketTransport a ρ ν rate ξ t x =
      ρ t x * ξ * Real.sqrt (cirWeakMarketValue u (t,x) / θ) := by
  subst θ
  rw [div_eq_mul_inv,inv_div,show cirWeakMarketValue u (t,x) * (rate/ν) =
    rate/ν * cirWeakMarketValue u (t,x) from mul_comm _ _,
    Real.sqrt_mul (div_pos hr (zero_lt_one.trans hν)).le]
  unfold cirMovingMarketTransport
  ring

/-- Here the manuscript order is s = n+1 on the light side and n on the heavy side.
The reference market belongs to C_t W^{s+3,∞}. Only the correlation requires
classical price derivatives of order s+3. -/
theorem cirMovingWeakMarket_inverse (hT : 0 < T) (hξ : 0 < ξ) (hb : 1 < b)
    (hp : 0 < a₀) (hg : r < 1)
    (hu : ∀ t x, a₀ ≤ cirWeakMarketValue u (t,x) ∧ cirWeakMarketValue u (t,x) ≤ a₁)
    (hρ : ∀ t x, |ρ t x| ≤ r) (ht : ∀ x, Continuous (fun t => ρ t x))
    {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ k < n+4, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hB : ∀ k ≤ n+4, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    (∃ h : CIRMovingMarketData n a ρ a₀ a₁ r,
      HasCIRMovingLocalMarketInverse (b := b) (ξ := ξ) hν hr h) ∧
    (∀ t x, cirMovingMarketDrift a b t x =
      (deriv ((a) t * cirStationaryPriceDensity b) x +
        cirWeakMarketValue u (t,x) * cirStationaryPriceDensity b x) / (2 * cirStationaryPriceDensity b x)) ∧
    ∀ j x, cirMovingMarketScore b j x =
      deriv (fun z => Real.log (cirPriceBandWeight j z)) x -
        deriv (cirStationaryPriceDensity b) x / cirStationaryPriceDensity b x := by
  have h := cirMovingMarketData_of_weakMarket u ρ hp hg hu hρ ht hM hd hB
  obtain ⟨G,hG⟩ := exists_cirMovingContinuousCoordinates (n := n+2) u
  exact ⟨⟨h,cirMovingMarket_localInverse hν hr h hT hξ A G (fun _ _ => rfl) hG⟩,
    fun t => cirMovingMarketDrift_eq hb t (h.varianceJets.differentiable 0 t),
    cirMovingMarketScore_eq hb⟩

end DufetelleMath.MathematicalFinance
