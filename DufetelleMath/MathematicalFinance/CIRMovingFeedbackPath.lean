/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingRankPath

/-! Continuity of the two rank currents between arbitrary choices
of source and target weights at a common price center. -/

open MeasureTheory TopologicalSpace
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ι : Type*} [TopologicalSpace ι] [FirstCountableTopology ι]
  {ν rate a₀ a₁ r B : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℝ) (heavy source : Bool)
  {s : ι → CIRMovingSurfaceAt a₀ a₁ r} {d : ι → CIRMovingDriftAt B}
  {α : ι → ℝ} (ha : ∀ t, 0 ≤ α t) (hb : ∀ t, α t ≤ rate/4)

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 (cirEnergyMeasure ν rate j source) : Type)
local notation "W" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Z" => (Lp ℝ 2 W : Type)

theorem continuous_cirMovingStateRankLift_apply (h : HasCIRMovingPricePath s d)
    (hα : Continuous α) {v : ι → Z} (hv : Continuous v) :
    Continuous (fun t => cirMovingStateRankLift hν hr j heavy (d t) (α t) (hb t) (v t)) := by
  have hu := (continuous_cirMovingInverseRankSection hν hr j heavy hb hα).clm_apply hv
  have hw := (continuous_cirMovingRankSection hν hr j heavy hb hα).clm_apply hv
  have hp := continuous_cirMovingPriceMap_apply μ (fun t x => ν/2*(d t).c x)
    (fun t => measurable_const.mul (d t).smooth_c.continuous.measurable)
    (fun t => (d t).rank_inverse_bound hν)
    (fun x => continuous_const.mul (h.transport x)) hu
  have hq := continuous_cirMovingPriceMap_apply μ
    (fun t x => (d t).D x - ν/2*(d t).c x)
    (fun t => (d t).smooth_D.continuous.measurable.sub
      (measurable_const.mul (d t).smooth_c.continuous.measurable))
    (fun t => (d t).rank_direct_bound hν)
    (fun x => (h.drift x).sub (continuous_const.mul (h.transport x))) hw
  exact hp.add hq

theorem continuous_cirMovingStateRank_apply (h : HasCIRMovingPricePath s d)
    (hα : Continuous α) {v : ι → H} (hv : Continuous v) :
    Continuous (fun t => cirMovingStateRank hν hr j heavy (d t) (α t) (ha t) (hb t) source (v t)) :=
  continuous_cirMovingStateRankLift_apply hν hr j heavy hb h hα
    (continuous_cirMovingStateMoment_apply hν hr j source ha hα hv)

omit [FirstCountableTopology ι] in
theorem continuous_cirMovingRankFlux_between (hα : Continuous α) :
    Continuous (fun t => (cirMovingRankSection hν hr j heavy (α t)
      ((hb t).trans_lt (by linarith))).comp
      (cirMovingRankObservation hν hr j source (α t) (ha t))) :=
  (continuous_cirMovingRankSection hν hr j heavy hb hα).clm_comp
    (continuous_cirMovingRankObservation hν hr j source ha hα)

end DufetelleMath.MathematicalFinance
