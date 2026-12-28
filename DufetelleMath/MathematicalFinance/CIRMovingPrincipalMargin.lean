/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPrincipalBound

/-! A positive strip with an explicit principal Gårding inequality for
the moving light graph. The width is independent of the price center
and of all price differentiation orders. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

private theorem absorb_rank_errors {p d α : ℝ} (hp : 0 < p) (hd : 0 ≤ d)
    (hα : 0 ≤ α) (ha : α ≤ p/(4*(d+1))) (x y m B : ℝ) :
    p/2*x^2 + y - B^2/p*m^2 ≤ p*x^2 + y - B*x*m - α*d*x^2 := by
  have hc : α*d ≤ p/4 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*(d+1))).mp ha
    nlinarith only [h,hα]
  have hy : B*x*m ≤ p/4*x^2+B^2/p*m^2 := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add,←mul_assoc p (B^2/p),mul_div_cancel₀ _ hp.ne']
    nlinarith only [sq_nonneg (p*x-2*B*m)]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg x),hy]

noncomputable def cirMovingPriceMargin (ν rate a₀ r : ℝ) :=
  (1-r)/2 * (a₀ / (cirMovingGradientConstant ν rate)^2)

theorem cirMovingPriceMargin_pos {ν rate a₀ r : ℝ} (ha₀ : 0 < a₀) (hr₁ : r < 1) :
    0 < cirMovingPriceMargin ν rate a₀ r := by
  have h := cirMovingGradientConstant_pos ν rate
  unfold cirMovingPriceMargin
  positivity

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

/-- The upper endpoint can be fixed using only factor parameters,
surface bounds and the correlation gap. -/
noncomputable def cirMovingPrincipalRadius (a₀ a₁ r : ℝ) :=
  min (rate/8) (cirMovingPriceMargin ν rate a₀ r /
    (4*(a₁/2 * cirMovingRankFluxCost hν hr false + 1)))

theorem cirMovingPrincipalRadius_range {a₀ a₁ r : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hr₁ : r < 1) :
    0 < cirMovingPrincipalRadius hν hr a₀ a₁ r ∧
    cirMovingPrincipalRadius hν hr a₀ a₁ r < rate/4 := by
  have hp := cirMovingPriceMargin_pos (ν := ν) (rate := rate) ha₀ hr₁
  have hd := cirMovingRankFluxCost_nonneg hν hr false
  have hn := ha₀.trans_le ha₁
  unfold cirMovingPrincipalRadius
  exact ⟨lt_min (by positivity) (by positivity),lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩

variable (j : ℤ)
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]

/-- On the explicit nonempty strip the variable-surface principal
diagonal controls both gradients up to an ordinary mass cost. The
centering uses the original gamma law throughout. -/
theorem cirMovingPrincipal_garding {a₀ a₁ r : ℝ} (ξ : ℝ)
    {a ρ : ℝ → ℝ} (ha₀ : 0 < a₀) (ha : Measurable a)
    (hae : ∀ x, a₀ ≤ a x ∧ a x ≤ a₁) (hr₁ : r < 1) (hρ : Measurable ρ)
    (hρb : ∀ x, |ρ x| ≤ r) (α : ℝ) (hα : 0 ≤ α)
    (hα₀ : α ≤ cirMovingPrincipalRadius hν hr a₀ a₁ r)
    (u : V) (hu : cirMovingCenteredObservation hν hr (j : ℝ) false α hα u = 0) :
    let p := cirMovingPriceMargin ν rate a₀ r
    let B := Real.sqrt a₁ * |ξ| * cirVerticalMomentCost ν rate
    let hstrip := hα₀.trans (cirMovingPrincipalRadius_range hν hr ha₀
      ((hae 0).1.trans (hae 0).2) hr₁).2.le
    p/2*‖X u‖^2 + (1-r)/2*ξ^2*‖Y u‖^2 - B^2/p*‖S u‖^2 ≤
      cirMovingPrincipalDiagonal hν hr j α hα hstrip a ρ ξ u := by
  intro p B hstrip
  have h := cirMovingPrincipal_lower hν hr j α hα hstrip u hu ξ ha₀.le ha hae hr₁.le hρ hρb
  have hp : 0 < p := cirMovingPriceMargin_pos ha₀ hr₁
  have hn := ha₀.trans_le ((hae 0).1.trans (hae 0).2)
  have hd := cirMovingRankFluxCost_nonneg hν hr false
  have ha' := hα₀.trans (min_le_right _ _)
  have hc := absorb_rank_errors hp
    (show 0 ≤ a₁/2 * cirMovingRankFluxCost hν hr false by positivity) hα ha'
    ‖X u‖ ((1-r)/2*ξ^2*‖Y u‖^2) ‖S u‖ B
  refine hc.trans (le_trans (le_of_eq ?_) h)
  dsimp only [p,B,cirMovingPriceMargin]
  ring

end DufetelleMath.MathematicalFinance
