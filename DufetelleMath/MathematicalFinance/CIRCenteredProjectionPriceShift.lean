/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftMoments
import DufetelleMath.MathematicalFinance.CIRConstantMeanOrthogonality

/-! Projecting out the original gamma marginal commutes with price translations. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j d : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0
local notation "P" => cirClosedConstantMeanLift hν hr j heavy
local notation "M" => cirClosedEnergyMarginal hν hr j heavy
local notation "U" => cirClosedEnergyGraph_priceShift ν₀ hr j d heavy

/-- The factor-constant marginal lift commutes with the physical price shift. -/
theorem cirClosedConstantMeanLift_comp_priceShift : (P).comp U = (U).comp P := by
  ext u : 1
  apply cirClosedEnergyGraph_state_injective hν hr j heavy
  apply Lp.ext
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
  let σ := (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
  let _ : IsFiniteMeasure σ := cirFactorEnergyMeasure_finite hν hr heavy
  have hfst : Measure.QuasiMeasurePreserving Prod.fst μ w := Measure.quasiMeasurePreserving_fst (ν := σ)
  let A (z : ℝ × ℝ) := (z.1+d,z.2)
  have hA : MeasurePreserving A μ (Measure.map A μ) := ⟨by fun_prop,rfl⟩
  have hAC : Measure.map A μ ≪ μ := Measure.absolutelyContinuous_of_le_smul
    (cirEnergyMeasure_map_priceShift_le ν₀ hr j d heavy)
  have hP₀ : S (P (U u)) =ᵐ[μ] fun z => M (U u) z.1 :=
    cirClosedConstantMeanLift_state_ae hν hr j heavy (U u)
  have hP₁ : S (U (P u)) =ᵐ[μ] fun z => S (P u) (A z) :=
    cirClosedEnergyGraph_priceShift_component_ae ν₀ hr j d heavy 0 (P u)
  have hM : (fun z : ℝ × ℝ => M (U u) z.1) =ᵐ[μ] fun z => M u (z.1+d) :=
    hfst.ae_eq_comp (cirClosedEnergyMarginal_priceShift_ae hν hr j d heavy u)
  have hPA : (fun z => S (P u) (A z)) =ᵐ[μ] fun z => M u (z.1+d) :=
    hA.quasiMeasurePreserving.ae_eq_comp (hAC.ae_eq (cirClosedConstantMeanLift_state_ae hν hr j heavy u))
  exact hP₀.trans (hM.trans (hP₁.trans hPA).symm)

/-- Subtracting the marginal commutes with translation, so the full-state
price jets give the projected price jets by applying one fixed map. -/
theorem cirClosedConstantCenter_comp_priceShift :
    let C := ContinuousLinearMap.id ℝ V-P
    C.comp U = (U).comp C := by
  intro C
  change (ContinuousLinearMap.id ℝ V-P).comp U = (U).comp (ContinuousLinearMap.id ℝ V-P)
  rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_sub,ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id,cirClosedConstantMeanLift_comp_priceShift hν hr j d heavy]

end DufetelleMath.MathematicalFinance
