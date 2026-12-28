/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankTest

/-! The vertical covariance against the stationary price section when
the conjugated state need not have zero stationary marginal. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Z" => (Lp ℝ 2 W : Type)
local notation "γ" => gammaMeasure ν rate
local notation "T" => cirRankOneFactorLift hν hr j false false
local notation "P" => cirLightFluxGammaMoment hν hr j
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "X" => cirClosedEnergyGraph_component ν rate μ 1
local notation "Y" => cirClosedEnergyGraph_component ν rate μ 2
local notation "K" => cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0
local notation "M" => cirClosedEnergyMarginal hν hr j false

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

theorem norm_cirLightGraphMarginal_le (u : V) : ‖M u‖ ≤ ‖S u‖ := by
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  have h₁ : MemLp (fun _ : ℝ => (1 : ℝ)) 2 γ := memLp_const _
  have he : M u = cirClosedEnergyFactorMoment hν hr j false h₁ 0 u := by
    apply Lp.ext
    filter_upwards [cirClosedEnergyMarginal_ae hν hr j false u,
      cirClosedEnergyFactorMoment_ae hν hr j false h₁ 0 u] with x hm hf
    rw [hm,hf]
    simp
  rw [he]
  simpa using cirClosedEnergyFactorMoment_norm_le hν hr j false h₁ 0 u

/-- The nonzero marginal of the conjugated state is retained explicitly
in the vertical integration by parts. -/
theorem cirLightGraphVerticalMoment (u : V) :
    P (Y u) = Real.sqrt (rate/ν) • (ν • (K u - M u)) := by
  rw [←cirClosedEnergy_verticalMoment_eq hν hr j false u]
  let g := cirClosedEnergyFactorMoment hν hr j false (cirSqrtFactor_memLp hν hr) 2 u
  apply Lp.ext
  filter_upwards [cirLightFluxGammaMoment_ae hν hr j (Y u),
    cirClosedEnergyFactorMoment_ae hν hr j false (cirSqrtFactor_memLp hν hr) 2 u,
    Lp.coeFn_smul (Real.sqrt (rate/ν)) g] with x hx hg hs
  rw [hx,hs,Pi.smul_apply,smul_eq_mul]
  change g x = _ at hg
  rw [hg,←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by
    have hν' := zero_lt_one.trans hν
    dsimp only
    rw [show rate*y/ν = rate/ν*y by ring,Real.sqrt_mul (by positivity),mul_assoc]

noncomputable def cirVerticalMomentCost (ν rate : ℝ) :=
  Real.sqrt (rate/ν)*ν*(Real.sqrt (1+1/ν)+1)

theorem norm_cirLightGraphVerticalMoment_le (u : V) :
    ‖P (Y u)‖ ≤ cirVerticalMomentCost ν rate * ‖S u‖ := by
  have hν' := zero_lt_one.trans hν
  have hK := (cirClosedEnergyNormalizedMoments_norm_le hν hr j false u).1
  have h := (norm_sub_le (K u) (M u)).trans
    (add_le_add hK (norm_cirLightGraphMarginal_le hν hr j u))
  rw [cirLightGraphVerticalMoment hν hr j u,norm_smul,norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_of_nonneg hν'.le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hν'.le)
    (Real.sqrt_nonneg _)).trans_eq ?_
  unfold cirVerticalMomentCost
  ring

/-- The mixed mean term costs one mass norm and one price derivative,
uniformly in the price band. No stationary centering is required. -/
theorem cirMovingCovarianceMass_bound (u : V)
    {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b) (hc : ∀ x, |b x| ≤ B) :
    |∫ z, b z.1 * T (P (X u)) z * Y u z ∂μ| ≤ B * ‖X u‖ * (cirVerticalMomentCost ν rate * ‖S u‖) := by
  have hB := (abs_nonneg _).trans (hc 0)
  rw [cirLightRankSection_test hν hr j _ _ hb hc]
  have hX : ‖P (X u)‖ ≤ ‖X u‖ := (cirClosedEnergyNormalizedMoments_norm_le hν hr j false u).2
  exact (cirAbsPivotPairing_le _ _ hB hb.aestronglyMeasurable (ae_of_all _ hc)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hX hB) (norm_cirLightGraphVerticalMoment_le hν hr j u)
      (norm_nonneg _) (by positivity))

end DufetelleMath.MathematicalFinance
