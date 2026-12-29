/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingDiagonalBalance
import DufetelleMath.MathematicalFinance.CIRMovingCenterFlux

/-! Read the ranked light balance directly from the physical jet equation and source graph. -/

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
local notation "A" => cirMovingLightDiagonal hν hr j s d hT'
local notation "D" => cirMovingFluxPath (a₀:=a₀) (a₁:=a₁) (r:=r) (ξ:=ξ) hν hr j false d
local notation "Dev" => cirMovingPhysicalDeviation hν hr j s hT'
local notation "hb[" t "]" => (cirMovingCommonTilt_range (ξ:=ξ) (B:=B) hν hr
  (s t) (t).2.1 ((t).2.2.trans hT')).2.2.2
local notation "Bal[" t "]" => IsCIRMovingRankBalance hν hr j (s t) ξ (d t) (t:ℝ) hb[t]

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
local notation "Flux" => (Lp (H × H) 2 τ)
local notation "π[" t "]" => clampTimeInterval hT t

def HasCIRMovingGraphBalance (E : CIRPhysicalJetEquation ν rate (j:ℝ) T) : Prop :=
  ∀ (g : G) (f : Flux), E.light g = E.raw f →
    ∀ᵐ t ∂τ, Bal[π[t]] (g.val.1 t) (Dev (π[t]) (g.val.1 t)) (g.val.2 t) (f t)

theorem cirMovingGraphBalance_ae {E : CIRPhysicalJetEquation ν rate (j:ℝ) T}
    (h : IsCIRMovingJetEquation hν hr j s d hT hT' E) :
    HasCIRMovingGraphBalance hν hr j s d hT hT' E := by
  intro g f he
  refine ((h.1 g).and (h.2.2.1 f)).mono ?_
  intro t ht
  have he' := congrArg (fun y : Lp Y 2 τ => y t) he
  have eq := ht.1.symm.trans (he'.trans ht.2)
  let test (a : Θ) : Prop := Bal[a] (g.val.1 t) (Dev a (g.val.1 t)) (g.val.2 t) (f t)
  exact (congrArg test (cirMovingProjIcc_eq_clamp hT t)).mp
    (cirMovingLightDiagonal_balance hν hr j s d hT' (π₀ t) (g.val.1 t) (g.val.2 t) (f t) eq)

end DufetelleMath.MathematicalFinance
