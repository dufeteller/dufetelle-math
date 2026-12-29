/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingGraphNonneg
import DufetelleMath.MathematicalFinance.CIRLightStateObservation

/-! The reconstructed state has nonnegative total light trace at every date under the exact signed decomposition. -/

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
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i:ℝ) false)]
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

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
local notation "Graph" => cirEnergyJetGraph (ν:=ν) (rate:=rate) hT false j
local notation "Tr" => cirJetTrace (ν:=ν) (rate:=rate) hT false j
local notation "Flux" => (Lp (H × H) 2 τ)
local notation "Eqn" => CIRPhysicalJetEquation ν rate (j:ℝ) T

/-- Decomposition on the time-continuous graph, before lifting to the
zero-initial graph carrying the weak time derivative. -/
def HasCIRMovingLightDecomposition (u : Graph) (f : Flux) : Prop :=
  ∀ᵐ t ∂τ, Dec[π[t]] (u.val.2 t) (Dev (π[t]) (u.val.2 t)) (f t)

def IsCIRMovingGraphPositive (u : Graph) : Prop :=
  ∀ t : Θ, ∀ᵐ z ∂μe, 0 ≤ Real.exp ((R-L*t.val)*z.2/2) + u.val.1 t z

local notation "Decomp" => HasCIRMovingLightDecomposition hν hr j s d hT hT' m q
local notation "Pos" => IsCIRMovingGraphPositive (a₀:=a₀) (a₁:=a₁) (r:=r)
  (B:=B) (ξ:=ξ) hν hr j hT

def HasCIRMovingResolvedPositivity (E : Eqn) : Prop :=
  ∀ (u : Graph) (f : Flux), (∃ g : G, u = Tr g ∧ E.light g = E.raw f) →
    Decomp u f → Pos u

theorem cirMovingResolved_nonneg {Q N : ℝ} (hc : HasCIRMovingCovariance s d ν rate ξ)
    (hp : ∀ t, ContDiff ℝ 1 (m t).q) (hq : Continuous q)
    (hl : ∀ t x, (d t).score x = cirPriceBandScore (j:ℝ) x - q x)
    (hQ : ∀ x, |q x| ≤ Q) (hm : ∀ t x, |deriv (m t).q x| ≤ N)
    (hξ : 0 < ξ) (htol : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε)
    {E : Eqn} (h : IsCIRMovingJetEquation hν hr j s d hT hT' E) :
    HasCIRMovingResolvedPositivity hν hr j s d hT hT' m q E := by
  intro u f hu hf
  let g : G := hu.choose
  have he : u = Tr g := hu.choose_spec.1
  have hd : Decomp (Tr g) f := (congrArg (fun z : Graph => Decomp z f) he).mp hf
  have ha := cirMovingGraphBalance_ae hν hr j s d hT hT' h g f hu.choose_spec.2
  have hg := cirMovingGraph_freeze hν hr j s d hT hT' m q hc hp hq hl hQ hm g f hd ha
  have hn : Pos (Tr g) := cirMovingGraph_nonneg hν hr j s d hT hT' m hξ htol g hg
  exact (congrArg (fun z : Graph => Pos z) he).mpr hn

end DufetelleMath.MathematicalFinance
