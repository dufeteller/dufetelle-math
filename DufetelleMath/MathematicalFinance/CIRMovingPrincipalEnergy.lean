/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPrincipalBase
import DufetelleMath.MathematicalFinance.CIRGardingBudgetClosure
import DufetelleMath.MathematicalFinance.CIRMovingGammaEnergy
/-! Common principal Gårding estimate with explicit tail compensation
for the original-gamma light problem and local heavy problem. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace

private theorem combine_principal_budgets {p χ β C x y m d g A B : ℝ}
    (hg : g^2 = m^2+x^2+y^2)
    (hA : p/2*x^2 + χ*y^2 - β*m^2 ≤ A)
    (hB : A ≤ B + p/4*x^2 + C*d^2) :
    min (p/4) χ*g^2 ≤ B + (β+min (p/4) χ)*m^2 + C*d^2 := by
  rw [hg]
  have hx := mul_le_mul_of_nonneg_right (min_le_left (p/4) χ) (sq_nonneg x)
  have hy := mul_le_mul_of_nonneg_right (min_le_right (p/4) χ) (sq_nonneg y)
  linarith only [hx,hy,hA,hB]

noncomputable def cirMovingPrincipalCoercivity (ν rate a₀ r ξ : ℝ) :=
  min (cirMovingPriceMargin ν rate a₀ r/4) ((1-r)/2*ξ^2)

theorem cirMovingPrincipalCoercivity_pos {ν rate a₀ r ξ : ℝ}
    (ha : 0 < a₀) (hgap : r < 1) (hξ : 0 < ξ) :
    0 < cirMovingPrincipalCoercivity ν rate a₀ r ξ := by
  have hp := cirMovingPriceMargin_pos (ν := ν) (rate := rate) ha hgap
  unfold cirMovingPrincipalCoercivity
  exact lt_min (by positivity) (by positivity)

variable {ν rate a₀ a₁ r : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℤ) (heavy : Bool)
    [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]
    (s : CIRMovingSurfaceAt a₀ a₁ r) (ξ : ℝ)

local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "M" => cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) heavy false
local notation "P" => cirMovingTailPotential hν hr (j : ℝ) heavy
local notation "κ" => cirMovingPrincipalCoercivity ν rate a₀ r ξ
local notation "β" => cirMovingPrincipalMass ν rate a₀ a₁ r ξ
local notation "C" => cirMovingShiftTailCost rate a₁ ξ (cirMovingPriceMargin ν rate a₀ r/4)
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r

/-- The two principal forms use the same coefficient bounds, tilt strip
and tail budget. At the heavy level the rank forcing belongs on the
right-hand side, so the estimate holds on the entire local graph. -/
theorem cirMovingPrincipalForm_garding (α : ℝ) (hα : 0 ≤ α) (ha : α ≤ R)
    (u : V) (hu : heavy = false → cirMovingCenteredObservation hν hr (j : ℝ) heavy α hα u = 0) :
    let hstrip := ha.trans (cirMovingPrincipalRadius_range hν hr s.positive
      ((s.bounds 0).1.trans (s.bounds 0).2) s.gap).2.le
    let J := cirMovingPrincipalRank hν hr j heavy α hα hstrip
    κ*‖u‖^2 ≤ cirMovingPrincipalForm hν hr (j : ℝ) heavy s ξ J α u u +
      (β+κ)*‖S u‖^2 + C*‖M u‖^2 := by
  intro hstrip J
  have hp := cirMovingPriceMargin_pos (ν := ν) (rate := rate) s.positive s.gap
  have h₀ := cirMovingPrincipalForm_both_base hν hr s ξ j heavy α hα ha hstrip u hu
  have h₁ := cirMovingPrincipalForm_tail hν hr (j : ℝ) heavy s ξ J hα hstrip
    (show 0 < cirMovingPriceMargin ν rate a₀ r/4 by positivity) u
  exact combine_principal_budgets (cirClosedEnergyGraph_norm_sq_eq_components u) h₀ h₁

/-- A common speed covers both conjugated principal forms on every
initial interval of the chosen strip. Lower-order currents are excluded
from this estimate and can use any remaining speed budget. -/
theorem cirMovingPrincipalForm_compensated (α : ℝ) (hα : 0 ≤ α) (ha : α ≤ R)
    {L : ℝ} (hL : C ≤ L/2)
    (u : V) (hu : heavy = false → cirMovingCenteredObservation hν hr (j : ℝ) heavy α hα u = 0) :
    let hstrip := ha.trans (cirMovingPrincipalRadius_range hν hr s.positive
      ((s.bounds 0).1.trans (s.bounds 0).2) s.gap).2.le
    let J := cirMovingPrincipalRank hν hr j heavy α hα hstrip
    let A := cirMovingPrincipalForm hν hr (j : ℝ) heavy s ξ J α
    κ*‖u‖^2 ≤ (A + (L/2) • P) u u + (β+κ)*‖S u‖^2 := by
  intro hstrip J A
  have h := cirMovingPrincipalForm_garding hν hr j heavy s ξ α hα ha u hu
  change κ*‖u‖^2 ≤ A u u + (β+κ)*‖S u‖^2 + C*‖M u‖^2 at h
  rw [add_apply,smul_apply,add_apply,smul_apply,smul_eq_mul,cirMovingTailPotential_apply_self]
  linarith only [h,mul_le_mul_of_nonneg_right hL (sq_nonneg ‖M u‖)]

/-- Uniform-in-time version for an arbitrary surface family with common
bounds. The same positive duration and coercivity constant work for
every price band and both weights. -/
theorem cirMovingPrincipal_uniform (surface : ℝ → CIRMovingSurfaceAt a₀ a₁ r)
    (hξ : 0 < ξ) {L : ℝ} (hL : 2*C+1 < L) :
    0 < R/(2*L) ∧ 0 < κ ∧ ∀ t : ℝ, 0 ≤ t → t ≤ R/(2*L) →
      let α := R-L*t
      ∃ (hα : 0 ≤ α) (hstrip : α ≤ rate/4),
        R/2 ≤ α ∧ α ≤ R ∧
        ∀ u : V, (heavy = false → cirMovingCenteredObservation hν hr (j : ℝ) heavy α hα u = 0) →
          let J := cirMovingPrincipalRank hν hr j heavy α hα hstrip
          let A := cirMovingPrincipalForm hν hr (j : ℝ) heavy (surface t) ξ J α
          κ*‖u‖^2 ≤ (A + (L/2) • P) u u + (β+κ)*‖S u‖^2 := by
  let h := surface 0
  have hR := cirMovingPrincipalRadius_range hν hr h.positive
    ((h.bounds 0).1.trans (h.bounds 0).2) h.gap
  have hp := cirMovingPriceMargin_pos (ν := ν) (rate := rate) h.positive h.gap
  have hC : 0 ≤ C := by unfold cirMovingShiftTailCost; positivity
  have hl : 0 < L := by linarith only [hL,hC]
  refine ⟨div_pos hR.1 (by positivity),cirMovingPrincipalCoercivity_pos h.positive h.gap hξ,?_⟩
  intro t ht hT α
  have ht' := gammaMovingTilt_stays_in_range (rate := rate) hR.1.le hl ht hT
  have ha : 0 ≤ α := (half_pos hR.1).le.trans ht'.1
  refine ⟨ha,ht'.2.1.trans hR.2.le,ht'.1,ht'.2.1,?_⟩
  intro u hu
  exact cirMovingPrincipalForm_compensated hν hr j heavy (surface t) ξ α ha ht'.2.1
    (L := L) (by linarith only [hL]) u hu

end DufetelleMath.MathematicalFinance
