/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRRankSourceContinuity
import DufetelleMath.MathematicalFinance.CIRPriceShiftSpatialForm

/-! Translating the heavy rank-one load computed from a light CIR state. -/

open Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "V₀" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "V₁" => (cirClosedEnergyGraph ν rate μ₁ : Type)
local notation "B" => (Lp ℝ ⊤ μ₁ : Type)
local notation "k" => cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).1 0
local notation "kx" => cirClosedEnergyFactorMoment hν hr j false (cirGammaFactorMoment_memLp hν hr).2 1

/-- The heavy normalized flux uses only the first two gamma moments of
the light state, with their original normalization. -/
theorem cirLightToHeavyPhysicalRankFlux_ae (a D c : B) (u : V₀) :
    cirLightToHeavyPhysicalRankFlux hν hr j a D c u =ᵐ[μ₁] fun z =>
      (a z/2)*kx u z.1*Real.sqrt (rate*z.2/ν) +
      (ν/2*c z)*k u z.1*(Real.sqrt (rate*z.2/ν))⁻¹ +
      (D z-ν/2*c z)*k u z.1*Real.sqrt (rate*z.2/ν) := by
  let β := (1/2 : ℝ) • a
  let γ := (ν/2) • c
  let δ := D-γ
  have h := cirLightToHeavyRankForcing_ae hν hr j (Lp.aestronglyMeasurable β) (Lp.aestronglyMeasurable γ)
    (Lp.aestronglyMeasurable δ) (ae_norm_le_Lp_top β) (ae_norm_le_Lp_top γ) (ae_norm_le_Lp_top δ) u
  filter_upwards [h,Lp.coeFn_smul (1/2 : ℝ) a,Lp.coeFn_smul (ν/2) c,Lp.coeFn_sub D γ]
    with z hf hβ hγ hδ
  change β z = _ at hβ
  change γ z = _ at hγ
  change δ z = _ at hδ
  change cirLightToHeavyPhysicalRankFlux hν hr j a D c u z = _ at hf
  rw [hf,hβ,hδ,hγ,Pi.smul_apply,Pi.smul_apply,Pi.sub_apply,hγ,Pi.smul_apply,smul_eq_mul]
  ring

variable (d : ℝ)

local notation "P" => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d false
local notation "S" => cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j d true

/-- The heavy rank-one flux commutes with price translation of both the
light state and the heavy coefficient fields. -/
theorem cirLightToHeavyPhysicalRankFlux_priceShift_ae (a D c : B) (u : V₀) :
    cirLightToHeavyPhysicalRankFlux hν hr j (S a) (S D) (S c) (P u) =ᵐ[μ₁] fun z =>
      cirLightToHeavyPhysicalRankFlux hν hr j a D c u (z.1+d,z.2) := by
  let hν₀ := lt_trans zero_lt_one hν
  let q := quasiMeasurePreserving_cirPriceShift hν₀ hr j d true
  let F := cirLightToHeavyPhysicalRankFlux hν hr j
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let η := (gammaMeasure ν rate).withDensity (ENNReal.ofReal ∘ (fun y : ℝ => 1+y))
  have : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure hν₀ hr
  have : IsLocallyFiniteMeasure η := IsLocallyFiniteMeasure.withDensity_ofReal (by fun_prop)
  let p₀ : Measure.QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) μ₁ w :=
    Measure.quasiMeasurePreserving_fst (ν := η)
  have hk := p₀.ae (cirClosedEnergyFactorMoment_priceShift_ae hν hr j d false
    (cirGammaFactorMoment_memLp hν hr).1 0 u)
  have hK := p₀.ae (cirClosedEnergyFactorMoment_priceShift_ae hν hr j d false
    (cirGammaFactorMoment_memLp hν hr).2 1 u)
  filter_upwards [cirLightToHeavyPhysicalRankFlux_ae hν hr j (S a) (S D) (S c) (P u),
    q.ae_eq_comp (cirLightToHeavyPhysicalRankFlux_ae hν hr j a D c u),
    cirPriceShiftCoefficient_ae hν₀ hr j d true a,cirPriceShiftCoefficient_ae hν₀ hr j d true D,
    cirPriceShiftCoefficient_ae hν₀ hr j d true c,hk,hK] with z h₁ h₀ ha hD hc hₖ hₖₓ
  let p := (z.1+d,z.2)
  let s := Real.sqrt (rate*z.2/ν)
  change F (S a) (S D) (S c) (P u) z = (S a z/2)*kx (P u) z.1*s +
    (ν/2*S c z)*k (P u) z.1*s⁻¹+(S D z-ν/2*S c z)*k (P u) z.1*s at h₁
  change F a D c u p = (a p/2)*kx u p.1*s+(ν/2*c p)*k u p.1*s⁻¹+(D p-ν/2*c p)*k u p.1*s at h₀
  change k (P u) z.1 = k u p.1 at hₖ
  change kx (P u) z.1 = kx u p.1 at hₖₓ
  change F (S a) (S D) (S c) (P u) z = F a D c u p
  rw [h₁,h₀,ha,hD,hc,hₖ,hₖₓ]

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

/-- The exact adjoint test transport also holds for the rank load from the
light time equation to the heavy local equation. -/
theorem cirLightToHeavyPhysicalRankSource_priceShift (a D c L : B) (u : V₀) (v : V₁) :
    cirLightToHeavyPhysicalRankSource hν hr j (S a) (S D) (S c)
      (cirPriceShiftTestScore hν hr j d true false L) (P u) v =
    cirLightToHeavyPhysicalRankSource hν hr j a D c L u
      (cirClosedEnergyGraph_priceShiftAdjoint hν hr j d true v) := by
  let F := cirLightToHeavyPhysicalRankFlux hν hr j
  let X (b : B) := cirEnergyFluxTestCoordinate hν hr j true false (Lp.aestronglyMeasurable b) (ae_norm_le_Lp_top b)
  let W := cirClosedEnergyGraph_priceShiftAdjoint hν hr j d true
  let L' := cirPriceShiftTestScore hν hr j d true false L
  change ⟪F (S a) (S D) (S c) (P u),X L' v⟫_ℝ = ⟪F a D c u,X L (W v)⟫_ℝ
  rw [L2.inner_def,L2.inner_def]
  simp only [Real.inner_apply]
  calc
    _ = ∫ z, F a D c u (z.1+d,z.2)*X L' v z ∂μ₁ := by
      apply integral_congr_ae
      filter_upwards [cirLightToHeavyPhysicalRankFlux_priceShift_ae hν hr j d a D c u] with z hz
      exact congrArg (fun r : ℝ => r*X L' v z) hz
    _ = ∫ z, F a D c u z*(cirPriceShiftWeight j d z.1*X L' v (z.1-d,z.2)) ∂μ₁ :=
      cirEnergy_integral_priceShift (lt_trans zero_lt_one hν) hr j d true (F a D c u) (X L' v)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [cirEnergyFluxTestCoordinate_priceShiftAdjoint_ae hν hr j d true false L v] with z hz
      exact congrArg (fun r : ℝ => F a D c u z*r) hz.symm

end DufetelleMath.MathematicalFinance
