/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingGraphBalance

/-! Freeze the signed light graph on the time interval of the two-weight solution. -/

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

theorem cirMovingGraph_freeze {Q N : ℝ} (hc : HasCIRMovingCovariance s d ν rate ξ)
    (hp : ∀ t, ContDiff ℝ 1 (m t).q) (hq : Continuous q)
    (hl : ∀ t x, (d t).score x = cirPriceBandScore (j:ℝ) x - q x)
    (hQ : ∀ x, |q x| ≤ Q) (hm : ∀ t x, |deriv (m t).q x| ≤ N)
    (g : G) (f : Lp (H × H) 2 τ)
    (hf : ∀ᵐ t ∂τ, Dec[π[t]] (g.val.1 t) (Dev (π[t]) (g.val.1 t)) (f t))
    (he : ∀ᵐ t ∂τ, Bal[π[t]] (g.val.1 t) (Dev (π[t]) (g.val.1 t)) (g.val.2 t) (f t)) :
    ∀ᵐ t ∂τ, Frozen[π[t]] (g.val.1 t) (g.val.2 t) := by
  refine (hf.and he).mono ?_
  intro t ht
  have ha := cirMovingCommonTilt_range hν hr (s (π[t])) (π[t]).2.1 ((π[t]).2.2.trans hT')
  exact cirMovingFluxDecomposition_freeze hν hr j _ ξ _ (m (π[t])) (π[t]) hb[π[t]]
    ha.1.le (hc (π[t])) (hp (π[t])) hq (hl (π[t])) hQ (hm (π[t])) _ _ _ _ ht.1 ht.2

end DufetelleMath.MathematicalFinance
