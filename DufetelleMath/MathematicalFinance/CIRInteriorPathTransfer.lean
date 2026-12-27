/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedInteriorLaw
import DufetelleMath.MathematicalFinance.CIRCalibratedPathObservation

/-! A martingale solution in the open half-plane for the same law, corrections,
prices and calibrated marginals. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {T : ℝ} {D : Type} [iG : NormedAddCommGroup D] [iS : NormedSpace ℝ D]
    {s : ℕ} (hT : 0 < T) (hs : 2 ≤ s)
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
    [iF : IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "Θ" => Icc (0 : ℝ) T
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Pair" => (Dir × Dir)
local notation "Factor" => (cirFactorDirections T : Type)
local notation "Param" => (Factor × Pair)
local notation "W" => (Θ → ℝ → ℝ)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Space" => cirPricingFieldSpace hT.le s

local notation "Uni" => HasCIRUniqueFormAdjoint (ν := ν) (rate := rate) 0
local notation "J[" a "," q "," r "," c "," w "," p "," m "," n "," e "]" =>
  cirPricingFormFamily hT hs hν hr ξ a q r c w p m n e

local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "jet[" q "]" => (fun t : Θ => q 0 t.val)

local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "Law" => IsCIRPerturbedRealizedPath (ν := ν) (rate := rate) hT ξ
local notation "Price" => HasCIRPerturbedPathPriceAdjoint (ν := ν) (rate := rate) hT

/-- A single correction and path family realizing both the analytic prices
and the prescribed one-date marginals on a neighborhood of the origin. -/
def HasCIRInteriorPathObservation (a : ℝ) (q c : B) (r : W) (Q : Path)
    (e : D →L[ℝ] Param) (w p : D → Space) (ρ : D → Θ → Measure State) : Prop :=
  ∃ m n : D → Pair, AnalyticAt ℝ m 0 ∧ AnalyticAt ℝ n 0 ∧ m 0 = 0 ∧ n 0 = 0 ∧
    ∃ R : D → Measure Traj, ∀ᶠ y in 𝓝 0,
      IsCIRJointCorrectionProfile (e y) (m y) (n y) ∧
      Uni (J[a,jet[q],r,(c 0),w,p,m,n,e]) y ∧
      Law a Q (c 0) (cirPricingObservedField hT hs (w y)) (cirPricingObservedField hT hs (p y))
        (e y) (J[a,jet[q],r,(c 0),w,p,m,n,e] y) (R y) ∧
      Price Q (J[a,jet[q],r,(c 0),w,p,m,n,e]) R y ∧
      IsCIRPerturbedInteriorLaw hT ν rate a ξ (c 0)
        (cirPricingObservedField hT hs (w y)) (cirPricingObservedField hT hs (p y))
        (e y) (R y) ∧
      ∀ t : Θ, (R y).map (fun v => v t) = ρ y t

def HasCIRInteriorPathTransfer (a : ℝ) (q c : B) (r : W) (Q : Path)
    (e : D →L[ℝ] Param) : Prop :=
  ∀ (w p : D → Space) (ρ : D → Θ → Measure State),
    HasCIRCalibratedPathObservation hT hs hν hr ξ a q c r Q e w p ρ →
    HasCIRInteriorPathObservation hT hs hν hr ξ a q c r Q e w p ρ

theorem cirInteriorPathTransfer (a : ℝ) (q c : B) (r : W) (Q : Path)
    (e : D →L[ℝ] Param) {r₀ δ : ℝ}
    (hball : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r₀ δ)
    (hc : IsCIRBoundedMultiplier (fun z : State => c 0 z.1 z.2)) :
    HasCIRInteriorPathTransfer hT hs hν hr ξ a q c r Q e := by
  intro w p ρ h
  obtain ⟨m,n,am,an,zm,zn,R,hR⟩ := h
  have he : ∀ᶠ y in 𝓝 0, ‖e y‖ ≤ δ := by
    have hc₀ : Tendsto (fun y => ‖e y‖) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero,norm_zero] using (e.continuous.norm.tendsto 0)
    exact (hc₀.eventually (gt_mem_nhds hball.radius_pos)).mono fun _ h₁ => h₁.le
  refine ⟨m,n,am,an,zm,zn,R,?_⟩
  refine (hR.and he).mono fun y hy => ?_
  have h₀ := hy.1
  have h₁ := h₀.2.2
  have hi := IsCIRPerturbedRealizedPath.interior hT hr hball hy.2
    ⟨hc,cirPricingObservedField_bounded hT hs (w y),cirPricingObservedField_bounded hT hs (p y)⟩ h₁.1
  exact ⟨h₀.1,h₀.2.1,h₁.1,h₁.2.1,hi,h₁.2.2⟩

end DufetelleMath.MathematicalFinance
