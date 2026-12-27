/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointCurrentGarding
import DufetelleMath.MathematicalFinance.CIRPerturbedVerticalGarding

/-! Linear dependence of the spatial form on the additional normalized currents. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

attribute [local instance] cirContinuousFormNormedGroup cirContinuousFormNormedSpace

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Dual" => (V →L[ℝ] ℝ)
local notation "Form" => (V →L[ℝ] Dual)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i
local notation "J" => cirJointCurrentForm hν hr j
local notation "Y" => cirPerturbedVerticalEnergyForm hν hr j false
local notation "W" => (B × B × B)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The covariance variation is evaluated through the vertical flux.
Both derivative contributions are linear in their own coefficient classes. -/
noncomputable def cirJointCurrentVariation (a b c d : E →L[ℝ] B) (L : B) : E →L[ℝ] Form :=
  let X := (cirLocalHorizontalFluxCoefficientMap hν hr j false).comp (a.prod (b.prod 0))
  let act := fun R : V →L[ℝ] H =>
    ((ContinuousLinearMap.compL ℝ V H H).flip R).comp (lpTopMultiplier μ 2)
  let A := (act S[1]).comp c
  let D := (act (cirClosedEnergyGraph_hardyMul hν hr j false false)).comp d
  let G := (Real.sqrt (rate/ν))⁻¹ • A + D
  let pair := ContinuousLinearMap.prodL (𝕜 := ℝ) (E := V) (F := H) (G := H) ℝ
  let src := cirPhysicalFluxPairSource hν hr j false L 0
  ((ContinuousLinearMap.compL ℝ V (H × H) Dual) src).comp
    (pair.toContinuousLinearMap.comp (X.prod G))

theorem cirJointCurrentVariation_apply (a b c d : E →L[ℝ] B) (L : B) (x : E) :
    cirJointCurrentVariation hν hr j a b c d L x = J (a x) (b x) (c x) (d x) L := rfl

/-- Linear response to the three transformed coefficients of the factor.
The light graph has zero factor score. -/
noncomputable def cirPerturbedVerticalVariation : W →L[ℝ] Form :=
  let T := cirFluxTestScoreCoefficientMap hν hr j false true
  let I : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  let pair := ((ContinuousLinearMap.compL ℝ V H ℝ).flip (S[2] + T 0)).comp I
  ((ContinuousLinearMap.compL ℝ V H Dual) pair).comp
    (cirPerturbedVerticalFluxHardy_bilinear hν hr j false)

theorem cirPerturbedVerticalVariation_apply (z : W) :
    cirPerturbedVerticalVariation hν hr j z = Y z 0 := by
  unfold cirPerturbedVerticalEnergyForm cirEnergyFluxForm
  dsimp only
  rw [ContinuousLinearMap.comp_zero,add_zero]
  rfl

end DufetelleMath.MathematicalFinance
