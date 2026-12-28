/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingHorizontalGradient
import DufetelleMath.MathematicalFinance.CIRTimeFactorMomentCenters

/-! The lower-order state moment uses the original gamma law after
removing the exponential tilt, including at the heavy level. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "W" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Z" => (Lp ℝ 2 W : Type)
local notation "γ" => gammaMeasure ν rate
local notation "P" => cirPivotFactorPairing hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1

/-- Damped first normalized moment on the fixed pivot. -/
noncomputable def cirMovingStateMoment (α : ℝ) (hα : 0 ≤ α) : H →L[ℝ] Z :=
  (P).comp (cirPivotInverseTilt hν j heavy α hα)

theorem norm_cirMovingStateMoment_le (α : ℝ) (hα : 0 ≤ α) :
    ‖cirMovingStateMoment hν hr j heavy α hα‖ ≤ Real.sqrt (1+1/ν) := by
  let D := cirPivotInverseTilt hν (rate := rate) j heavy α hα
  have hp := norm_cirPivotFactorPairing_le hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1
  have he : (∫ y, (rate*y/ν)^2 ∂γ) = 1+1/ν :=
    (DufetelleMath.Probability.gammaMeasure_normalizedFactor_moments hν hr).2.1
  exact ((P).opNorm_comp_le D).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (norm_cirPivotInverseTilt_le hν j heavy α hα)).trans
      (hp.trans_eq (congrArg Real.sqrt he)))

theorem cirMovingStateMoment_ae (i : ℤ) (α : ℝ) (hα : 0 ≤ α)
    (v : Lp ℝ 2 (cirEnergyMeasure ν rate (i : ℝ) heavy)) :
    cirMovingStateMoment hν hr (i : ℝ) heavy α hα v
      =ᵐ[volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (i : ℝ))]
        fun x => ∫ y, (rate*y/ν) * (Real.exp ((-α/2)*y) * v (x,y)) ∂γ := by
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  let _ : IsLocallyFiniteMeasure (volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (i : ℝ))) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  have hc := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr (i : ℝ) heavy)
  have hd := Measure.ae_ae_of_ae_prod (hc.ae_eq (cirPivotInverseTilt_ae hν (i : ℝ) heavy α hα v))
  refine (cirPivotFactorPairing_ae hν hr heavy i (cirGammaFactorMoment_memLp hν hr).1
    (cirPivotInverseTilt hν (i : ℝ) heavy α hα v)).trans ?_
  filter_upwards [hd] with x hx
  exact integral_congr_ae (hx.mono fun y hy => congrArg (rate*y/ν * ·) hy)

end DufetelleMath.MathematicalFinance
