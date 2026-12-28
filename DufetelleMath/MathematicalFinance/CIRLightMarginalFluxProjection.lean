/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredMarginalFluxLift
import DufetelleMath.MathematicalFinance.CIRNormalizedGammaMoments
import DufetelleMath.MathematicalFinance.CIRLightFluxMarginalZero

/-! Exact recovery of the scalar price flux by averaging the marginal lift. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)

local notation "μe" => cirEnergyMeasure ν rate j false
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "H" => (Lp ℝ 2 w : Type)
local notation "P" => cirLightFluxGammaMoment hν hr j

/-- Both normalized marginal lifts have unit original-gamma price-flux
moment. Their difference therefore lies in the centered source space. -/
theorem cirLightFluxGammaMoment_rankOneFactorLift (inverse : Bool) (g : H) :
    P (cirRankOneFactorLift hν hr j false inverse g) = g := by
  let γ := gammaMeasure ν rate
  let m (y : ℝ) := rate*y/ν
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  have hp : ∀ᵐ y ∂γ, 0 < m y := by
    let _ : NullSingletonClass γ := by unfold γ gammaMeasure; infer_instance
    filter_upwards [ae_nonneg_gammaMeasure ν rate,γ.ae_ne (0 : ℝ)] with y hy hy₀
    exact div_pos (mul_pos hr (lt_of_le_of_ne hy hy₀.symm)) (lt_trans zero_lt_one hν)
  have he (y : ℝ) : m y = y/(ν/rate) := by
    dsimp only [m]
    field_simp
  have hM : (∫ y, m y ∂γ) = 1 := by
    simpa only [he] using (cirGammaNormalizedWeight_moments hν hr).2.1
  let f := cirRankOneFactorLift hν hr j false inverse g
  have hAC := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr j false)
  apply Lp.ext
  filter_upwards [cirLightFluxGammaMoment_ae hν hr j f,
    Measure.ae_ae_of_ae_prod (hAC.ae_eq (cirRankOneFactorLift_ae hν hr j false inverse g))]
    with x hx hf
  change P f x = ∫ y, Real.sqrt (m y)*f (x,y) ∂γ at hx
  rw [hx]
  cases inverse
  · have e : (fun y => Real.sqrt (m y)*f (x,y)) =ᵐ[γ] fun y => g x*m y := by
      filter_upwards [hf,hp] with y hz hy
      change f (x,y) = g x*Real.sqrt (m y) at hz
      rw [hz,show Real.sqrt (m y)*(g x*Real.sqrt (m y)) = g x*(Real.sqrt (m y))^2 by ring,
        Real.sq_sqrt hy.le]
    rw [integral_congr_ae e,integral_const_mul,hM,mul_one]
  · have e : (fun y => Real.sqrt (m y)*f (x,y)) =ᵐ[γ] fun _ => g x := by
      filter_upwards [hf,hp] with y hz hy
      change f (x,y) = g x*(Real.sqrt (m y))⁻¹ at hz
      rw [hz,← mul_assoc,mul_comm (Real.sqrt (m y)) (g x),mul_assoc,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hy).ne',mul_one]
    rw [integral_congr_ae e]
    simp

theorem cirLightFluxGammaMoment_centeredMarginalFluxLift (g : H) :
    P (cirCenteredMarginalFluxLift hν hr j false g) = 0 := by
  change P (cirRankOneFactorLift hν hr j false false g - cirRankOneFactorLift hν hr j false true g) = 0
  rw [map_sub,cirLightFluxGammaMoment_rankOneFactorLift,cirLightFluxGammaMoment_rankOneFactorLift,sub_self]

end DufetelleMath.MathematicalFinance
