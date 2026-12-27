/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFactorFibreRestriction
import DufetelleMath.MathematicalFinance.CIRTimeEnergyWeightRestriction
import DufetelleMath.MathematicalFinance.CIRWeightedHardy

/-! Compatibility of square-root observations with the heavy-to-light restriction. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirTimeEnergyRestrictionGraphGroup cirTimeEnergyRestrictionGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ[" w "]" => cirEnergyMeasure ν rate j w
local notation "V[" w "]" => (cirClosedEnergyGraph ν rate μ[w] : Type)
local notation "U[" w "]" => cirClosedEnergyGraph_component ν rate μ[w] 0
local notation "S[" w "]" => cirProductPivotSections hν hr j w
local notation "L[" w "]" => cirClosedEnergyGraph_hardyMul hν hr j w false
local notation "X[" w "]" => cirClosedEnergyGraph_component ν rate μ[w] 1
local notation "R" => cirFactorFibreRestrictHeavy ν rate
local notation "c" => Real.sqrt (ν/rate)

/-- Restricting the heavy graph preserves both the square-root state and the
next price order given by the rescaled horizontal component. -/
theorem cirSquareRootFibre_restrictHeavy_ae
    (hμ : μ[false] ≤ (1 : ℝ≥0∞) • μ[true]) (u : V[false]) (v : V[true])
    (hu : u = cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ v) :
    (R ∘ S[true] (L[true] v) =ᵐ[volume] S[false] (L[false] u)) ∧
    (R ∘ S[true] (c • X[true] v) =ᵐ[volume] S[false] (c • X[false] u)) := by
  subst u
  let Q := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ
  have hac := Measure.absolutelyContinuous_of_le_smul hμ
  constructor
  · apply cirProductPivotSections_restrictHeavy_of_ae hν hr j
    filter_upwards [cirClosedEnergyGraph_hardyMul_ae hν hr j false false (Q v),
      hac.ae_eq (cirClosedEnergyGraph_hardyMul_ae hν hr j true false v),
      cirClosedEnergyGraph_restrictMeasure_component_ae ν rate ENNReal.one_ne_top hμ 0 v]
      with z hl hh hz
    exact hl.trans ((congrArg (Real.sqrt z.2 * ·) hz).trans hh.symm)
  · apply cirProductPivotSections_restrictHeavy_of_ae hν hr j
    filter_upwards [Lp.coeFn_smul c (X[false] (Q v)),hac.ae_eq (Lp.coeFn_smul c (X[true] v)),
      cirClosedEnergyGraph_restrictMeasure_component_ae ν rate ENNReal.one_ne_top hμ 1 v]
      with z hl hh hz
    exact hl.trans ((congrArg (c • ·) hz).trans hh.symm)

local notation "τ" => volume.restrict (Ioc 0 T)
variable (hT : 0 ≤ T)
local notation "G[" w "]" => timeContinuousImageGraph hT U[w]

/-- At almost every date the two time-energy coordinates have identical
physical fibre observations after restriction to the light factor measure. -/
theorem cirTimeEnergy_squareRootFibre_restrictHeavy_ae
    (u : G[false]) (v : G[true]) (hu : u = cirTimeEnergy_restrictHeavy hν hr j hT v) :
    ∀ᵐ t ∂τ, (R ∘ S[true] (L[true] (v.val.2 t)) =ᵐ[volume] S[false] (L[false] (u.val.2 t))) ∧
      (R ∘ S[true] (c • X[true] (v.val.2 t)) =ᵐ[volume] S[false] (c • X[false] (u.val.2 t))) := by
  have hμ : μ[false] ≤ (1 : ℝ≥0∞) • μ[true] := by
    rw [cirLightEnergyMeasure_eq_prod,one_smul]
    exact cirLightMeasure_le hν hr j true
  let Q := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ
  have he : u.val.2 = Q.compLpL 2 τ v.val.2 :=
    (congrArg (fun z : G[false] => z.val.2) hu).trans (cirTimeEnergy_restrictHeavy_state hν hr j hT v)
  refine (Q.coeFn_compLpL v.val.2).mono fun t ht => ?_
  have h : u.val.2 t = Q (v.val.2 t) := (congrArg (fun f : Lp V[false] 2 τ => f t) he).trans ht
  exact cirSquareRootFibre_restrictHeavy_ae hν hr j hμ (u.val.2 t) (v.val.2 t) h

end DufetelleMath.MathematicalFinance
