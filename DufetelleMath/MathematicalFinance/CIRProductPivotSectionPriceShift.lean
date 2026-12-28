/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProductPivotSections
import DufetelleMath.MathematicalFinance.CIRHeavyPivotSqrtFactorTransport

/-! Physical price shifts of CIR pivot sections and square-root observations. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "w" => cirPriceBandWeight j
local notation "μ" => volume.withDensity (ENNReal.ofReal ∘ w)
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "P" => (Lp ℝ 2 (cirEnergyMeasure ν rate j heavy) : Type)
local notation "S" => cirProductPivotSections hν hr j heavy
local notation "ν₀" => lt_trans zero_lt_one hν

/-- The factor-valued sections of a shifted pivot are the ordinary price
translations of its Hilbert-valued price field. -/
theorem cirProductPivotSections_priceShift_ae (d : ℝ) (u : P) :
    S (cirPriceShiftLp ν₀ hr j d heavy u) =ᵐ[μ] fun x => S u (x+d) := by
  let _ : IsFiniteMeasure γ := cirFactorEnergyMeasure_finite hν hr heavy
  let v := cirPriceShiftLp ν₀ hr j d heavy u
  have hw : Continuous w := by unfold cirPriceBandWeight; fun_prop
  have hp (x : ℝ) : 0 < w x := Real.exp_pos _
  have hVol : volume ≪ μ := withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (hp x)).ne')
  have hAC : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hU₀ := hVol.ae_le (cirProductPivotSections_apply_ae hν hr j heavy u)
  have hShift := (measurePreserving_add_right volume d).quasiMeasurePreserving.ae hU₀
  have hU : ∀ᵐ x ∂μ, (fun y => S u (x+d) y) =ᵐ[γ] fun y => u (x+d,y) := hAC.ae_le hShift
  have hV : ∀ᵐ x ∂μ, (fun y => v (x,y)) =ᵐ[γ] fun y => u (x+d,y) :=
    Measure.ae_ae_of_ae_prod (cirPriceShiftLp_ae ν₀ hr j d heavy u)
  filter_upwards [cirProductPivotSections_apply_ae hν hr j heavy v,hU,hV] with x h₀ h₁ h₂
  exact Lp.ext (h₀.trans (h₂.trans h₁.symm))

end DufetelleMath.MathematicalFinance
