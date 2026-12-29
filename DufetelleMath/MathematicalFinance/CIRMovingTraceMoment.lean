/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingReadUntilt
import DufetelleMath.MathematicalFinance.CIRScalarMomentFiber

/-! A reversed gamma observation gives the physical moment of every trace. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory
variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
local notation "γ" => gammaMeasure ν rate
local notation "W[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)
local notation "μe[" j "]" => cirEnergyMeasure ν rate (j:ℝ) false

/-- The order-zero reversed test is exactly the original gamma moment
of the physical trace. This applies to every pivot value. -/
theorem cirMovingTraceMoment_ae (j : ℤ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ)
    {α : ℝ} (ha : 0 ≤ α) (u : Lp ℝ 2 μe[j]) :
    cirVariableGammaPivotPairing hν hr (j:ℝ) false (cirMovingGammaClass hψ ha) u =ᵐ[volume]
      fun x => ∫ y, ψ y * cirPivotInverseTilt hν (rate:=rate) (j:ℝ) false α ha u (x,y) ∂γ := by
  let k := cirMovingGammaClass hψ ha
  have hw : volume ≪ W[j] :=
    withDensity_absolutelyContinuous' (continuous_cirScalarPriceWeight j).measurable.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun z => (ENNReal.ofReal_pos.mpr (cirScalarPriceWeight_pos j z)).ne')
  let _ : IsLocallyFiniteMeasure W[j] := IsLocallyFiniteMeasure.withDensity_ofReal
    (continuous_cirScalarPriceWeight j)
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (zero_lt_one.trans hν) hr
  have hac := Measure.absolutelyContinuous_of_le (cirLightMeasure_le hν hr (j:ℝ) false)
  have he := cirPivotInverseTilt_ae hν (rate:=rate) (j:ℝ) false α ha u
  rw [cirVariableGammaPivotPairing_apply]
  refine hw.ae_eq ?_
  filter_upwards [cirPivotFactorPairing_ae hν hr false j (Lp.memLp k) u,
    Measure.ae_ae_of_ae_prod (hac.ae_eq he)] with x hm hx
  refine hm.trans (integral_congr_ae ?_)
  filter_upwards [cirMovingGammaClass_ae hψ ha,hx] with y hk hy
  rw [show k y = _ from hk,hy,cirMovingGammaTest]
  change Real.exp (-α*y/2)*ψ y*u (x,y) = ψ y*(Real.exp ((-α/2)*y)*u (x,y))
  rw [show (-α/2)*y = -α*y/2 by ring]
  ring

end DufetelleMath.MathematicalFinance
