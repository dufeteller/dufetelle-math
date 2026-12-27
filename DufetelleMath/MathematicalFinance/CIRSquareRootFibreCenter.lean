/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProductPivotSections
import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyFamily
import DufetelleMath.MathematicalFinance.CIRWeightedHardy

/-! The two physical square-root observations are independent of the price center. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirUniformTimeEnergyGraphGroup cirUniformTimeEnergyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)

local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "S[" j "]" => cirProductPivotSections hν hr (j : ℝ) heavy
local notation "L[" j "]" => cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) heavy false
local notation "X[" j "]" => cirClosedEnergyGraph_component ν rate μ[j] 1
local notation "U[" j "]" => cirClosedEnergyGraph_component ν rate μ[j] 0
local notation "V[" j "]" => (cirClosedEnergyGraph ν rate μ[j] : Type)
local notation "ν₀" => zero_lt_one.trans hν
local notation "c" => Real.sqrt (ν/rate)
local notation "A[" i "," j "]" => cirClosedEnergyGraph_changeCenter ν₀ hr (i : ℝ) (j : ℝ) heavy

private theorem volume_ac_squareRootFibreBand (j : ℝ) : volume ≪ ω[j] := by
  have hw : Continuous (cirPriceBandWeight j) := by unfold cirPriceBandWeight; fun_prop
  exact withDensity_absolutelyContinuous' hw.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne')

/-- Equality of physical pivots gives equality of the factor sections at Lebesgue
almost every price, even when the weights in price are different. -/
theorem cirProductPivotSections_eq_of_eq_ae (i j : ℝ)
    (u : Lp ℝ 2 μ[i]) (v : Lp ℝ 2 μ[j]) (he : u =ᵐ[μ[i]] v) :
    S[i] u =ᵐ[volume] S[j] v := by
  let _ : IsFiniteMeasure γ := cirFactorEnergyMeasure_finite hν hr heavy
  have hi := (volume_ac_squareRootFibreBand i).ae_le (cirProductPivotSections_apply_ae hν hr i heavy u)
  have hj := (volume_ac_squareRootFibreBand j).ae_le (cirProductPivotSections_apply_ae hν hr j heavy v)
  have hv : ∀ᵐ x ∂ω[i], (fun y => u (x,y)) =ᵐ[γ] fun y => v (x,y) :=
    Measure.ae_ae_of_ae_prod he
  filter_upwards [hi,hj,(volume_ac_squareRootFibreBand i).ae_le hv] with x hx hy hz
  exact Lp.ext (hx.trans (hz.trans hy.symm))

/-- The factor-valued price state and its horizontal derivative commute with
change of center. -/
theorem cirSquareRootFibre_changeCenter_ae (i j : ℝ)
    [IsLocallyFiniteMeasure μ[i]] [IsLocallyFiniteMeasure μ[j]] (v : V[j]) :
    (S[i] (L[i] (A[j,i] v)) =ᵐ[volume] S[j] (L[j] v)) ∧
    (S[i] (c • X[i] (A[j,i] v)) =ᵐ[volume] S[j] (c • X[j] v)) := by
  have hac : μ[i] ≪ μ[j] := Measure.absolutelyContinuous_of_le_smul
    (cirEnergyMeasure_center_le ν₀ hr j i heavy)
  constructor
  · apply cirProductPivotSections_eq_of_eq_ae hν hr heavy i j
    filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr i heavy false (A[j,i] v),
      hac.ae_eq (cirClosedEnergyGraph_hardyMul_ae hν hr j heavy false v),
      cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr j i heavy 0 v] with z hi hj hz
    exact hi.trans ((congrArg (Real.sqrt z.2 * ·) hz).trans hj.symm)
  · apply cirProductPivotSections_eq_of_eq_ae hν hr heavy i j
    filter_upwards [Lp.coeFn_smul c (X[i] (A[j,i] v)),hac.ae_eq (Lp.coeFn_smul c (X[j] v)),
      cirClosedEnergyGraph_changeCenter_component_ae ν₀ hr j i heavy 1 v] with z hi hj hz
    exact hi.trans ((congrArg (c • ·) hz).trans hj.symm)

end DufetelleMath.MathematicalFinance
