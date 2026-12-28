/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftGraph
import DufetelleMath.MathematicalFinance.CIRCenteredTimeEnergy
import DufetelleMath.MathematicalFinance.CIRPhysicalFluxMaps

/-! Original gamma moments under translations of the price coordinate. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace DufetelleMath.MathematicalFinance

private theorem cirEnergyMeasure_ae_originalGamma {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j : ℝ) (heavy : Bool) {p : ℝ × ℝ → Prop}
    (hp : ∀ᵐ z ∂cirEnergyMeasure ν rate j heavy, p z) :
    ∀ᵐ x ∂volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j),
      ∀ᵐ y ∂gammaMeasure ν rate, p (x,y) := by
  let γ := gammaMeasure ν rate
  have : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (by linarith) hr
  exact Measure.ae_ae_of_ae_prod ((Measure.absolutelyContinuous_of_le
    (cirLightMeasure_le hν hr j heavy)).ae_le hp)

/-- A gamma factor moment of a translated closed jet is the horizontal
translate of its original moment. -/
theorem cirClosedEnergyFactorMoment_priceShift_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j h : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 (gammaMeasure ν rate)) (i : Fin 3)
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirClosedEnergyFactorMoment hν hr j heavy hψ i
        (cirClosedEnergyGraph_priceShift (by linarith : 0 < ν) hr j h heavy u)
      =ᵐ[volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)]
      fun x => cirClosedEnergyFactorMoment hν hr j heavy hψ i u (x+h) := by
  let u' := cirClosedEnergyGraph_priceShift (by linarith : 0 < ν) hr j h heavy u
  have hE := cirEnergyMeasure_ae_originalGamma hν hr j heavy
    (cirClosedEnergyGraph_priceShift_component_ae (by linarith : 0 < ν) hr j h heavy i u)
  filter_upwards [cirClosedEnergyFactorMoment_ae hν hr j heavy hψ i u',
    (cirPriceBandMeasure_quasiMeasurePreserving_add j h).ae_eq_comp
      (cirClosedEnergyFactorMoment_ae hν hr j heavy hψ i u), hE] with x h₀ h₁ h₂
  simp only [Function.comp_apply] at h₁
  rw [h₀,h₁]
  apply integral_congr_ae
  filter_upwards [h₂] with y hy
  exact congrArg (fun t => ψ y*t) hy

/-- The original gamma marginal of a translated state is the corresponding
price translate of its marginal. -/
theorem cirClosedEnergyMarginal_priceShift_ae {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j h : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirClosedEnergyGraph ν rate (cirEnergyMeasure ν rate j heavy)) :
    cirClosedEnergyMarginal hν hr j heavy
        (cirClosedEnergyGraph_priceShift (by linarith : 0 < ν) hr j h heavy u)
      =ᵐ[volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)]
      fun x => cirClosedEnergyMarginal hν hr j heavy u (x+h) := by
  let u' := cirClosedEnergyGraph_priceShift (by linarith : 0 < ν) hr j h heavy u
  have hE := cirEnergyMeasure_ae_originalGamma hν hr j heavy
    (cirClosedEnergyGraph_priceShift_component_ae (by linarith : 0 < ν) hr j h heavy 0 u)
  filter_upwards [cirClosedEnergyMarginal_ae hν hr j heavy u',
    (cirPriceBandMeasure_quasiMeasurePreserving_add j h).ae_eq_comp
      (cirClosedEnergyMarginal_ae hν hr j heavy u), hE] with x h₀ h₁ h₂
  simp only [Function.comp_apply] at h₁
  rw [h₀,h₁]
  exact integral_congr_ae h₂

/-- Horizontal translation preserves the closed subspace with zero
original gamma marginal. -/
noncomputable def cirCenteredGraph_priceShift {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j h : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)] :
    cirCenteredGraphSubmodule hν hr j heavy →L[ℝ] cirCenteredGraphSubmodule hν hr j heavy := by
  let V := cirCenteredGraphSubmodule hν hr j heavy
  let M := cirClosedEnergyMarginal hν hr j heavy
  let Q := cirClosedEnergyGraph_priceShift (by linarith : 0 < ν) hr j h heavy
  refine (Q.comp V.subtypeL).codRestrict V fun u => ?_
  change M (Q u.val) = 0
  have h₀ : M u.val = 0 := u.prop
  apply Lp.ext
  have hM := cirClosedEnergyMarginal_priceShift_ae hν hr j h heavy u.val
  change M (Q u.val) =ᵐ[_] fun x => M u.val (x+h) at hM
  rw [h₀] at hM
  exact hM.trans (((cirPriceBandMeasure_quasiMeasurePreserving_add j h).ae_eq_comp
    (Lp.coeFn_zero ℝ 2 _)).trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- The centered translation has the uniform price-band bound. -/
theorem cirCenteredGraph_priceShift_norm_le {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (j h : ℝ) (heavy : Bool) [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]
    (u : cirCenteredGraphSubmodule hν hr j heavy) :
    ‖cirCenteredGraph_priceShift hν hr j h heavy u‖ ≤ Real.exp (|h|/2)*‖u‖ :=
  cirClosedEnergyGraph_priceShift_norm_le (by linarith : 0 < ν) hr j h heavy u.val

end DufetelleMath.MathematicalFinance
