/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredProjectionPriceCenter
import DufetelleMath.MathematicalFinance.CIRHeavyRankPriceShift

/-! Normalized CIR rank fluxes describe the same physical flux at every price center. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance
open DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" j "," b "]" => cirEnergyMeasure ν rate j b
local notation "V[" j "," b "]" => (cirClosedEnergyGraph ν rate μ[j,b] : Type)
local notation "B[" j "," b "]" => (Lp ℝ ⊤ μ[j,b] : Type)
local notation "w[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "K[" j "," b "]" => cirClosedEnergyFactorMoment hν hr j b (cirGammaFactorMoment_memLp hν hr).1 0
local notation "D[" j "," b "]" => cirClosedEnergyFactorMoment hν hr j b (cirGammaFactorMoment_memLp hν hr).2 1

/-- The diagonal and cross terms of the rank flux have one normalized
pointwise expression at either weight. -/
theorem cirLinearizedRankOneFlux_coefficients_ae (j : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure μ[j,heavy]] (a d c : B[j,heavy]) (u : V[j,heavy]) :
    cirLinearizedRankOneFlux hν hr j heavy a d c u =ᵐ[μ[j,heavy]] fun z =>
      (a z/2)*D[j,heavy] u z.1*Real.sqrt (rate*z.2/ν) +
      (ν/2*c z)*K[j,heavy] u z.1*(Real.sqrt (rate*z.2/ν))⁻¹ +
      (d z-ν/2*c z)*K[j,heavy] u z.1*Real.sqrt (rate*z.2/ν) := by
  let β := (1/2 : ℝ) • a
  let γ := (ν/2) • c
  let δ := d-γ
  have h := cirRankOneHorizontalFlux_ae hν hr j heavy (Lp.aestronglyMeasurable β) (Lp.aestronglyMeasurable γ)
    (Lp.aestronglyMeasurable δ) (ae_norm_le_Lp_top β) (ae_norm_le_Lp_top γ) (ae_norm_le_Lp_top δ) u
  filter_upwards [h,Lp.coeFn_smul (1/2 : ℝ) a,Lp.coeFn_smul (ν/2) c,Lp.coeFn_sub d γ]
    with z hf hβ hγ hδ
  change β z = _ at hβ
  change γ z = _ at hγ
  change δ z = _ at hδ
  change cirLinearizedRankOneFlux hν hr j heavy a d c u z = _ at hf
  rw [hf,hβ,hδ,hγ,Pi.smul_apply,Pi.smul_apply,Pi.sub_apply,hγ,Pi.smul_apply,smul_eq_mul]
  ring

include hν hr in
private theorem quasiMeasurePreserving_cirEnergyMeasure_fst (j : ℝ) (heavy : Bool) :
    Measure.QuasiMeasurePreserving Prod.fst μ[j,heavy] w[j] := by
  let η := (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let _ : IsFiniteMeasure η := cirFactorEnergyMeasure_finite hν hr heavy
  exact Measure.quasiMeasurePreserving_fst (ν := η)

/-- The normalized rank flux is unchanged by localizing the same state and coefficients at another price center. -/
theorem cirLinearizedRankOneFlux_changeCenter_ae (j k : ℝ) (heavy : Bool)
    [IsLocallyFiniteMeasure μ[j,heavy]] [IsLocallyFiniteMeasure μ[k,heavy]]
    (a₀ d₀ c₀ : B[j,heavy]) (a₁ d₁ c₁ : B[k,heavy]) (u : V[j,heavy])
    (ha : a₀ =ᵐ[μ[k,heavy]] a₁) (hd : d₀ =ᵐ[μ[k,heavy]] d₁) (hc : c₀ =ᵐ[μ[k,heavy]] c₁) :
    cirLinearizedRankOneFlux hν hr j heavy a₀ d₀ c₀ u =ᵐ[μ[k,heavy]]
      cirLinearizedRankOneFlux hν hr k heavy a₁ d₁ c₁ (cirClosedEnergyGraph_changeCenter ν₀ hr j k heavy u) := by
  let U := cirClosedEnergyGraph_changeCenter ν₀ hr j k heavy u
  have hAC := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr j k heavy)
  have hf := quasiMeasurePreserving_cirEnergyMeasure_fst hν hr k heavy
  have hK := hf.ae_eq_comp (cirClosedEnergyFactorMoment_changeCenter_ae hν hr j k heavy
    (cirGammaFactorMoment_memLp hν hr).1 0 u)
  have hD := hf.ae_eq_comp (cirClosedEnergyFactorMoment_changeCenter_ae hν hr j k heavy
    (cirGammaFactorMoment_memLp hν hr).2 1 u)
  filter_upwards [hAC.ae_eq (cirLinearizedRankOneFlux_coefficients_ae hν hr j heavy a₀ d₀ c₀ u),
    cirLinearizedRankOneFlux_coefficients_ae hν hr k heavy a₁ d₁ c₁ U,ha,hd,hc,hK,hD] with z h₀ h₁ ha hd hc hk hdx
  change K[k,heavy] U z.1 = K[j,heavy] u z.1 at hk
  change D[k,heavy] U z.1 = D[j,heavy] u z.1 at hdx
  rw [h₀,h₁,ha,hd,hc,hk,hdx]

/-- The heavy rank flux computed from a light state has the same price-center compatibility. -/
theorem cirLightToHeavyPhysicalRankFlux_changeCenter_ae (j k : ℝ)
    [IsLocallyFiniteMeasure μ[j,false]] [IsLocallyFiniteMeasure μ[k,false]]
    (a₀ d₀ c₀ : B[j,true]) (a₁ d₁ c₁ : B[k,true]) (u : V[j,false])
    (ha : a₀ =ᵐ[μ[k,true]] a₁) (hd : d₀ =ᵐ[μ[k,true]] d₁) (hc : c₀ =ᵐ[μ[k,true]] c₁) :
    cirLightToHeavyPhysicalRankFlux hν hr j a₀ d₀ c₀ u =ᵐ[μ[k,true]]
      cirLightToHeavyPhysicalRankFlux hν hr k a₁ d₁ c₁ (cirClosedEnergyGraph_changeCenter ν₀ hr j k false u) := by
  let U := cirClosedEnergyGraph_changeCenter ν₀ hr j k false u
  have hAC := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr j k true)
  have hf := quasiMeasurePreserving_cirEnergyMeasure_fst hν hr k true
  have hK := hf.ae_eq_comp (cirClosedEnergyFactorMoment_changeCenter_ae hν hr j k false
    (cirGammaFactorMoment_memLp hν hr).1 0 u)
  have hD := hf.ae_eq_comp (cirClosedEnergyFactorMoment_changeCenter_ae hν hr j k false
    (cirGammaFactorMoment_memLp hν hr).2 1 u)
  filter_upwards [hAC.ae_eq (cirLightToHeavyPhysicalRankFlux_ae hν hr j a₀ d₀ c₀ u),
    cirLightToHeavyPhysicalRankFlux_ae hν hr k a₁ d₁ c₁ U,ha,hd,hc,hK,hD] with z h₀ h₁ ha hd hc hk hdx
  change K[k,false] U z.1 = K[j,false] u z.1 at hk
  change D[k,false] U z.1 = D[j,false] u z.1 at hdx
  rw [h₀,h₁,ha,hd,hc,hk,hdx]

end DufetelleMath.MathematicalFinance
