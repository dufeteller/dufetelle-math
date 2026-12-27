/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRGardingBudgetClosure

/-! Combining the diagonal budgets with the two principal dissipation margins. -/

open MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- Allocate a quarter of the horizontal principal margin to each of the
rank-one gradient and principal score terms, and half of the vertical
margin to the score. The unused dissipation absorbs the remaining first
factor moment for sufficiently small variance. -/
theorem cirStationaryGarding_of_diagonal_budgets {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j false))
    {a x y M₀ M₁ M₂ M₃ M₄ H₀ H₁ H₂ : ℝ}
    (ha : 0 < a) (ha₁ : a ≤ 1) (hx : 0 < x) (hy : 0 < y)
    (hm₀ : 0 ≤ M₀) (hm₁ : 0 ≤ M₁) (hm₂ : 0 ≤ M₂) (hm₃ : 0 ≤ M₃) (hm₄ : 0 ≤ M₄)
    (hh₀ : 0 ≤ H₀) (hh₁ : 0 ≤ H₁) (hh₂ : 0 ≤ H₂)
    (ha₂ : a ≤ ((y/2)/(4*(4/rate^2)*(H₀+H₁+H₂+1)))^2)
    (energy principal affineGradient rankGradient principalScore affineScore rankScore reaction : ℝ)
    (hEnergy : energy = principal+(affineGradient-rankGradient)+
      (principalScore+affineScore-rankScore)+reaction)
    (hBounds :
      let μ := cirEnergyMeasure ν rate j false
      let S := cirClosedEnergyGraph_component ν rate μ 0 u
      let X := cirClosedEnergyGraph_component ν rate μ 1 u
      let Y := cirClosedEnergyGraph_component ν rate μ 2 u
      let H := cirClosedEnergyGraph_hardyMul hν hr j false false u
      a*x*‖X‖^2+y*‖Y‖^2-M₀*‖S‖^2 ≤ principal ∧
      |affineGradient| ≤ M₁*‖S‖^2+H₀*(a+Real.sqrt a)*‖H‖^2 ∧
      |rankGradient| ≤ a*(x/4)*‖X‖^2+M₂*‖S‖^2 ∧
      |principalScore| ≤ a*(x/4)*‖X‖^2+(y/2)*‖Y‖^2+H₁*(a+Real.sqrt a)*‖H‖^2 ∧
      |affineScore| ≤ M₃*‖S‖^2+H₂*(a+Real.sqrt a)*‖H‖^2 ∧
      |rankScore|+|reaction| ≤ M₄*‖S‖^2) :
    let κ := min (a*(x/2)) (y/4)
    let β := M₀+M₁+M₂+M₃+M₄+(H₀+H₁+H₂)*(a+Real.sqrt a)*(2*ν/rate)+κ
    0 < κ ∧ 0 ≤ β ∧ κ*‖u‖^2 ≤ energy +
      β*‖cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate j false) 0 u‖^2 := by
  intro κ β
  obtain ⟨hp,hag,hrg,hps,has,hl⟩ := hBounds
  have hBudget :
      let μ := cirEnergyMeasure ν rate j false
      let C := cirClosedEnergyGraph_component ν rate μ
      let H := cirClosedEnergyGraph_hardyMul hν hr j false false
      a*(x/2)*‖C 1 u‖^2+(y/2)*‖C 2 u‖^2-(M₀+M₁+M₂+M₃+M₄)*‖C 0 u‖^2 -
        (H₀+H₁+H₂)*(a+Real.sqrt a)*‖H u‖^2 ≤ energy := by
    dsimp only at hp hag hrg hps has hl ⊢
    nlinarith only [hp, hag, hrg, hps, has, hl, hEnergy,
      neg_abs_le affineGradient, le_abs_self rankGradient, neg_abs_le principalScore,
      neg_abs_le affineScore, le_abs_self rankScore, neg_abs_le reaction]
  have h := cirStationaryGarding_of_variance_tail_budget hν hr j
    (dx := x/2) (dy := y/2) (C₀ := M₀+M₁+M₂+M₃+M₄) (C₁ := H₀+H₁+H₂)
    (by positivity) (by positivity) (by positivity) (by positivity) ha ha₁ ha₂ u energy hBudget
  dsimp only at h
  rw [show y/2/2 = y/4 by ring] at h
  exact h

end DufetelleMath.MathematicalFinance
