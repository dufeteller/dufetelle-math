/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingLocalAdditive
import DufetelleMath.MathematicalFinance.CIRMovingWeakRelative

/-! The moving market branch in the weak price topology, obtained by normalizing each additive increment by the reference surface. -/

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

/-- The order on the light side is s = n+1. Inputs have s+2 weak price derivatives and the
reference has s+3. This identifies the analytic fixed point in the physical jets. -/
theorem cirMovingWeakMarket_additiveBranch (hn : 3 ≤ n) (hT : 0 < T) (hξ : 0 < ξ) (hb : 1 < b)
    (hp : 0 < a₀) (hg : r < 1)
    (hu : ∀ t x, a₀ ≤ cirWeakMarketValue u (t,x) ∧ cirWeakMarketValue u (t,x) ≤ a₁)
    (hρ : ∀ t x, |ρ t x| ≤ r) (ht : ∀ x, Continuous (fun t => ρ t x))
    {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ k < n+4, ∀ t, Differentiable ℝ (iteratedDeriv k (ρ t)))
    (hB : ∀ k ≤ n+4, ∀ t x, ‖iteratedDeriv k (ρ t) x‖ ≤ M) :
    ∃ (g : CIRMovingMarketData n a ρ a₀ a₁ r) (h : CIRMovingMarketData (n+1) a ρ a₀ a₁ r),
      HasCIRMovingLocalAdditiveBranch (b := b) (ξ := ξ) hν hr g h (by omega) := by
  obtain ⟨g,h,hrel⟩ := cirMovingWeakMarket_relativeBranch hν hr u ρ hn hT hξ hb hp hg hu hρ ht hM hd hB
  have hf : HasCIRUniformPricePath (n+2) (a) :=
    (hasCIRUniformPricePath_of_weakMarket (n := n+3) u).lower
  exact ⟨g,h,HasCIRMovingLocalRelativeBranch.additive hν hr g h (by omega) hf hrel⟩

end DufetelleMath.MathematicalFinance
