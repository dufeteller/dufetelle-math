/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTotalVerticalFlux

/-! A uniform small-ball estimate in the paired CIR source norm. -/

open MeasureTheory Set

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem currentBound_small {K A t B ε : ℝ} (ξ : ℝ)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (ht : 0 ≤ t) (hB : 0 ≤ B) (he : 0 ≤ ε) (hs : ε ≤ 1) :
    K * max ε (ξ^2*((2+ε)*ε)) * (t*A+B) ≤
      K * max 1 (3*ξ^2) * max 1 A * ε * (t+B) := by
  have hm : max ε (ξ^2*((2+ε)*ε)) ≤ max 1 (3*ξ^2)*ε := by
    refine max_le ((one_mul ε).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) he)) ?_
    have h : 2+ε ≤ 3 := by linarith
    calc
      _ ≤ ξ^2*(3*ε) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h he) (sq_nonneg _)
      _ = 3*ξ^2*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) he
  have hn : t*A+B ≤ max 1 A * (t+B) := by
    rw [mul_add,mul_comm t]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
      ((one_mul B).symm.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hm hK) hn (by positivity)
    (by positivity)).trans_eq (by ring)

/-- Explicit constant for the entire local ball of radius one. -/
noncomputable def cirTotalVerticalFluxConstant (ν rate ξ : ℝ) :=
  cirPerturbedVerticalFluxConstant ν rate * max 1 (3*ξ^2) * max 1 (cirFactorReferenceSize ν rate)

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Θ" => Icc (0 : ℝ) T
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u

/-- Uniform in the horizon, price order and centers. The coefficient size
is measured by a common bound for the drift, volatility and Euler derivative. -/
theorem exists_cirTotalVerticalFlux_small (n : ℕ) (u : cirPairedEnergyJet hν hr hT n)
    (ξ : ℝ) {e b : Θ → ℝ → ℝ} {ε : ℝ}
    (he : IsCIRFactorCoefficient e ε) (hb : IsCIRFactorCoefficient b ε)
    (hd : ∀ t y, 0 < y → ‖y*deriv (e t) y‖ ≤ ε)
    (hc : ∀ y, 0 < y → Continuous (fun t => y*deriv (e t) y)) (hs : ε ≤ 1) :
    HasCIRTotalVerticalFlux hν hr hT n u (cirVerticalCurrentValue ν rate hT ξ e b)
      (cirTotalVerticalFluxConstant ν rate ξ * ε * (Real.sqrt T + N[n,u])) := by
  have hn : 0 ≤ N[n,u] := (norm_nonneg _).trans
    ((norm_cirEnergyJetCoord_le hν hr hT false (n+1) u.val.1 0 0).trans (le_max_left _ _))
  have hk : 0 ≤ cirPerturbedVerticalFluxConstant ν rate := by
    unfold cirPerturbedVerticalFluxConstant
    have := zero_lt_one.trans hν
    positivity
  have ha : 0 ≤ cirFactorReferenceSize ν rate := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hc' := currentBound_small ξ hk ha (Real.sqrt_nonneg T) hn he.nonneg hs
  have H := exists_cirTotalVerticalFlux hν hr hT n u ξ he hb hd hc
  refine H.elim fun U hU => hU.elim fun f hf => hf.elim fun g hg => ?_
  exact ⟨U,f,g,hg.1.trans hc',hg.2⟩

end DufetelleMath.MathematicalFinance
