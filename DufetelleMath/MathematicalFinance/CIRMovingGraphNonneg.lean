/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingGraphFreeze
import DufetelleMath.MathematicalFinance.CIRMovingTotalPositivity

/-! Trace positivity of the resolved frozen balance, including the initial time. -/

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

variable {ε : ℝ} (m : Icc (0:ℝ) T → CIRMovingIncrementAt ε) (q : ℝ → ℝ)
local notation "π[" t "]" => clampTimeInterval hT t
local notation "Dec[" t "]" => IsCIRMovingFluxDecomposition hν hr j (s t) (d t)
  (R-L*(t:ℝ)) hb[t] q (m t).p (m t).q
local notation "Frozen[" t "]" => IsCIRMovingFrozenBalance (ξ:=ξ) hν hr j false
  (s t) (d t) (m t) (t:ℝ) hb[t]

def HasCIRMovingGraphNonneg : Prop :=
  0 < ξ → IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε → ∀ g : G,
    (∀ᵐ t ∂τ, Frozen[π[t]] (g.val.1 t) (g.val.2 t)) →
    ∀ t : Θ, ∀ᵐ z ∂μe, 0 ≤ Real.exp ((R-L*t.val)*z.2/2) + zeroTracePivotTrace hT S g t z

theorem cirMovingGraph_nonneg : HasCIRMovingGraphNonneg hν hr j s d hT hT' m := by
  intro hξ htol g hg
  refine cirMovingFrozenBalance_nonneg hν hr hT j false hξ (fun t => s (π[t]))
    (fun t => d (π[t])) (fun t => m (π[t])) hT' htol g ?_
  have hi₀ : ∀ᵐ t ∂τ, t ∈ Ioc (0:ℝ) T := ae_restrict_mem measurableSet_Ioc
  refine (hg.and hi₀).mono ?_
  intro t ht
  have hi : t ∈ Icc (0:ℝ) T := ⟨ht.2.1.le,ht.2.2⟩
  let test (a : ℝ) : Prop := ∃ ha : R-L*a ≤ rate/4, IsCIRMovingFrozenBalance (ξ:=ξ)
    hν hr j false (s (π[t])) (d (π[t])) (m (π[t])) a ha (g.val.1 t) (g.val.2 t)
  have he : (π[t]).val = t := congrArg Subtype.val (clampTimeInterval_apply_of_mem hT hi)
  exact (congrArg test he).mp ⟨hb[π[t]],ht.1⟩

end DufetelleMath.MathematicalFinance
