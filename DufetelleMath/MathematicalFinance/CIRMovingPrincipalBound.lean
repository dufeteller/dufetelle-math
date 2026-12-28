/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankFlux
import DufetelleMath.MathematicalFinance.CIRMovingCovarianceMoment
import DufetelleMath.MathematicalFinance.CIRMovingPrincipalSplit
import DufetelleMath.MathematicalFinance.CIRMovingPrincipalSurface

/-! Principal energy after restoring the original-gamma rank-one flux
in the fixed light pivot with a variable variance surface. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

section RankPerturbation

variable (j : ℝ) (heavy : Bool)
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "T" => cirRankOneFactorLift hν hr j heavy false
local notation "Q" => cirPivotFactorPairing hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2

/-- The diagonal cost of changing both factors of the projection is
linear in the tilt, uniformly over price centers. -/
theorem cirMovingRankFluxDiagonal_bound (α : ℝ) (hα : 0 ≤ α) (hstrip : α ≤ rate/4)
    (X : H) {a : ℝ × ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (ha : AEStronglyMeasurable a μ) (hae : ∀ᵐ z ∂μ, |a z| ≤ A) :
    let J := cirMovingRankFlux hν hr j heavy α hα hstrip X
    |∫ z, a z*(J - T (Q X)) z*X z ∂μ| ≤
      A*(α * cirMovingRankFluxCost hν hr heavy * ‖X‖)*‖X‖ := by
  intro J
  have hn : ‖J-T (Q X)‖ ≤ α * cirMovingRankFluxCost hν hr heavy * ‖X‖ :=
    ContinuousLinearMap.le_of_opNorm_le _ (norm_cirMovingRankFlux_sub_le hν hr j heavy α hα hstrip) X
  exact (cirAbsPivotPairing_le _ X hA ha hae).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hA) (norm_nonneg _))

end RankPerturbation

variable (j : ℤ)
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "T" => cirRankOneFactorLift hν hr (j : ℝ) false false
local notation "P" => cirLightFluxGammaMoment hν hr (j : ℝ)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]

/-- Principal diagonal before absorbing small terms. The horizontal
flux includes the actual conjugated rank-one operator. The opposite
vertical shifts are lower-order terms handled by the tail estimate. -/
noncomputable def cirMovingPrincipalDiagonal (α : ℝ) (hα : 0 ≤ α) (hstrip : α ≤ rate/4)
    (a ρ : ℝ → ℝ) (ξ : ℝ) (u : V) : ℝ :=
  let J := cirMovingRankFlux hν hr (j : ℝ) false α hα hstrip (X u)
  ∫ z, a z.1/2*(X u-J) z*X u z + ρ z.1*Real.sqrt (a z.1)*ξ*X u z*Y u z +
    ξ^2/2*(Y u z)^2 ∂μ

/-- Principal inequality on the full light centered graph before
choosing the upper endpoint of the strip. -/
theorem cirMovingPrincipal_lower (α : ℝ) (hα : 0 ≤ α) (hstrip : α ≤ rate/4)
    (u : V) (hu : cirMovingCenteredObservation hν hr (j : ℝ) false α hα u = 0)
    {a₀ a₁ r : ℝ} (ξ : ℝ) {a ρ : ℝ → ℝ} (ha₀ : 0 ≤ a₀) (ha : Measurable a)
    (hae : ∀ x, a₀ ≤ a x ∧ a x ≤ a₁) (hr₁ : r ≤ 1) (hρ : Measurable ρ)
    (hρb : ∀ x, |ρ x| ≤ r) :
    (1-r)/2*(a₀*(‖X u‖ / cirMovingGradientConstant ν rate)^2+ξ^2*‖Y u‖^2) -
      Real.sqrt a₁*|ξ| *‖X u‖*(cirVerticalMomentCost ν rate * ‖S u‖) -
      a₁/2*(α * cirMovingRankFluxCost hν hr false * ‖X u‖)*‖X u‖ ≤
      cirMovingPrincipalDiagonal hν hr j α hα hstrip a ρ ξ u := by
  let J := cirMovingRankFlux hν hr (j : ℝ) false α hα hstrip (X u)
  let A (x : ℝ) := a x/2
  let B (x : ℝ) := ρ x * Real.sqrt (a x) * ξ
  have hA : Measurable A := by unfold A; fun_prop
  have hB : Measurable B := by unfold B; fun_prop
  have hA' (x : ℝ) : |A x| ≤ a₁/2 := by
    unfold A
    rw [abs_of_nonneg (div_nonneg (ha₀.trans (hae x).1) (by norm_num))]
    exact div_le_div_of_nonneg_right (hae x).2 (by norm_num)
  have hB' (x : ℝ) : |B x| ≤ Real.sqrt a₁*|ξ| := by
    unfold B
    rw [abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (Real.sqrt_nonneg _) ((hρb x).trans hr₁)).trans
        (Real.sqrt_le_sqrt (hae x).2)) (abs_nonneg _)
  have hAm : AEStronglyMeasurable (fun z => A z.1) μ := (hA.comp measurable_fst).aestronglyMeasurable
  have hAe : ∀ᵐ z ∂μ, |A z.1| ≤ a₁/2 := ae_of_all _ fun z => hA' z.1
  have hs := cirMovingPrincipal_split (X u) (Y u) (T (P (X u))) J (ξ^2/2) hAm hAe
    ((hB.comp measurable_fst).aestronglyMeasurable) (ae_of_all _ fun z => hB' z.1)
  have hz := cirLightRankSection_cancel hν hr (j : ℝ) (X u) hA hA'
  have hc := cirMovingCovarianceMass_bound hν hr (j : ℝ) u hB hB'
  have he := cirMovingRankFluxDiagonal_bound hν hr (j : ℝ) false α hα hstrip (X u)
    ((abs_nonneg _).trans (hA' 0)) hAm hAe
  have hp := cirMovingSurfacePrincipal_coercivity hν hr j false α hα hstrip u hu
    (P (X u)) (Y u) (ξ := ξ) ha₀ ((ha.comp measurable_fst).aestronglyMeasurable)
    (ae_of_all _ fun z => hae z.1) hr₁ ((hρ.comp measurable_fst).aestronglyMeasurable)
    (ae_of_all _ fun z => hρb z.1)
  dsimp only at hs hp he
  rw [hz,add_zero] at hs
  refine le_trans ?_ (le_of_eq hs.symm)
  rw [sub_eq_add_neg _ (Real.sqrt a₁*|ξ| *‖X u‖*(cirVerticalMomentCost ν rate * ‖S u‖))]
  exact sub_le_sub (add_le_add hp ((neg_le_neg hc).trans (neg_abs_le _)))
    ((le_abs_self _).trans he)

end DufetelleMath.MathematicalFinance
