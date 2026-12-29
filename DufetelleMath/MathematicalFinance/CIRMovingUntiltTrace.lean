/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingUntiltGraph
import Foundations.Analysis.MovingInverseTrace
import DufetelleMath.MathematicalFinance.CIRPhysicalPivotDensity

/-! The inverse tilt is exact on continuous light traces for every date and band. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open InnerProductSpace
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate T a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (j : ℤ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r) (d : Icc (0:ℝ) T → CIRMovingDriftAt B)
  (hT : 0 ≤ T) (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0:ℝ) T
local notation "π₀" => projIcc 0 T hT
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "Y" => (V →L[ℝ] ℝ)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "X" => cirClosedEnergyGraph_component ν rate μe 1
local notation "J" => hilbertPivotMass S
local notation "G" => zeroTraceTimeGraph (μ:=τ) J 0
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ
local notation "P" => cirMovingTailPotential hν hr (j:ℝ) false

local notation "D" => cirMovingTestPath hν hr j s hT'
local notation "α[" t "]" => R-L*(t:ℝ)
local notation "ha[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr (s t)
  (t).2.1 ((t).2.2.trans hT')).1.le
local notation "D₀[" t "]" => cirPivotInverseTilt hν (rate:=rate) (j:ℝ) false α[t] ha[t]
local notation "C" => (L/2) • P
local notation "Tr[" g "]" => zeroTracePivotTrace hT S g

def HasCIRMovingUntiltTrace : Prop :=
  ∀ g w : G, (∀ᵐ t ∂τ, w.val.1 t = D (π₀ t) (g.val.1 t)) →
    ∀ t : Θ, Tr[w] t = D₀[t] (Tr[g] t)

theorem cirMovingUntilt_trace : HasCIRMovingUntiltTrace hν hr j s hT hT' := by
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  refine zeroTrace_movingTest_trace hT S D (fun t => D₀[t])
    (denseRange_cirClosedEnergyGraph_state hν hr (j:ℝ) false)
    (continuous_cirMovingTestPath hν hr j s hT hT')
    (cirMovingTestPath_symmetric hν hr j s hT') ?_ ?_
  · exact fun t => cirPivotInverseTilt_symmetric hν (j:ℝ) false α[t] ha[t]
  · exact fun t => cirEnergyGraph_inverseTilt_state hν hr (j:ℝ) false α[t] ha[t]

end DufetelleMath.MathematicalFinance
