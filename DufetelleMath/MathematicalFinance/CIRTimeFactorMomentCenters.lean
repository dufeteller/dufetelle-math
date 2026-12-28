/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPivotFactorMomentTrace
import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyFamily

/-! Change of price center for continuous physical gamma moments. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000
set_option quotPrecheck false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (heavy : Bool)

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "γ" => gammaMeasure ν rate
local notation "w[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "H[" j "]" => (Lp ℝ 2 (μ[j]) : Type)

/-- The factor-pairing operator is the original gamma integral of the physical pivot class. -/
theorem cirPivotFactorPairing_ae (j : ℤ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (u : H[j]) :
    cirPivotFactorPairing hν hr (j : ℝ) heavy hψ u =ᵐ[w[j]]
      fun x => ∫ y, ψ y*u (x,y) ∂γ := by
  let _ : IsLocallyFiniteMeasure (w[j]) := IsLocallyFiniteMeasure.withDensity_ofReal (by unfold cirPriceBandWeight; fun_prop)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ν₀ hr
  have hμ : (w[j]).prod γ ≤ (1 : ℝ≥0∞) • μ[j] := by
    simpa only [one_smul] using cirLightMeasure_le hν hr (j : ℝ) heavy
  let A := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hμ
  have h := Measure.ae_ae_of_ae_prod (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hμ u)
  change productL2FactorPairing (w[j]) hψ (A u) =ᵐ[w[j]] _
  refine (productL2FactorPairing_ae (w[j]) hψ (A u)).trans ?_
  filter_upwards [h] with x hx
  exact integral_congr_ae (hx.mono fun y hy => congrArg (ψ y * ·) hy)

private theorem volume_ac_priceMomentWeight (j : ℤ) : volume ≪ w[j] := by
  have h : Continuous (cirPriceBandWeight (j : ℝ)) := by unfold cirPriceBandWeight; fun_prop
  exact withDensity_absolutelyContinuous' h.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')

/-- The original gamma integral of a price-factor pivot is unchanged by a price localization change. -/
theorem cirPivotFactorPairing_changeCenter_ae (j k : ℤ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (u : H[j]) :
    cirPivotFactorPairing hν hr (k : ℝ) heavy hψ (cirEnergyPivot_changeCenter ν₀ hr heavy j k u) =ᵐ[volume]
      cirPivotFactorPairing hν hr (j : ℝ) heavy hψ u := by
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ν₀ hr
  let A := cirEnergyPivot_changeCenter ν₀ hr heavy j k
  have hv : A u =ᵐ[μ[k]] u := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (cirEnergyMeasure_center_le ν₀ hr (j : ℝ) (k : ℝ) heavy) u
  have h := Measure.ae_ae_of_ae_prod ((Measure.absolutelyContinuous_of_le
    (cirLightMeasure_le hν hr (k : ℝ) heavy)).ae_eq hv)
  have he : (fun x => ∫ y, ψ y*(A u) (x,y) ∂γ) =ᵐ[w[k]] fun x => ∫ y, ψ y*u (x,y) ∂γ :=
    h.mono fun x hx => integral_congr_ae (hx.mono fun y hy => congrArg (ψ y * ·) hy)
  exact ((volume_ac_priceMomentWeight k).ae_eq ((cirPivotFactorPairing_ae hν hr heavy k hψ (A u)).trans he)).trans
    ((volume_ac_priceMomentWeight j).ae_eq (cirPivotFactorPairing_ae hν hr heavy j hψ u)).symm

/-- Transferring a pivot between weights preserves the same physical gamma moment. -/
theorem cirPivotFactorPairing_changeCenter_of_eq_ae (j k : ℤ)
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (u : H[j]) (v : H[k])
    (he : cirEnergyPivot_changeCenter ν₀ hr heavy j k u = v) :
    cirPivotFactorPairing hν hr (k : ℝ) heavy hψ v =ᵐ[volume]
      cirPivotFactorPairing hν hr (j : ℝ) heavy hψ u := by
  subst v
  exact cirPivotFactorPairing_changeCenter_ae hν hr heavy j k hψ u

end DufetelleMath.MathematicalFinance
