/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedMarketMarginal
import DufetelleMath.MathematicalFinance.CIRPricingPathTransfer

/-! Marginal identification for paths chosen by the analytic price observation. -/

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
def HasCIRCalibratedPathObservation (a : ℝ) (q c : B) (r : W) (Q : Path)
    (e : D →L[ℝ] Param) (w p : D → Space) (ρ : D → Θ → Measure State) : Prop :=
  ∃ m n : D → Pair, AnalyticAt ℝ m 0 ∧ AnalyticAt ℝ n 0 ∧ m 0 = 0 ∧ n 0 = 0 ∧
    ∃ R : D → Measure Traj, ∀ᶠ y in 𝓝 0,
      IsCIRJointCorrectionProfile (e y) (m y) (n y) ∧
      Uni (J[a,jet[q],r,(c 0),w,p,m,n,e]) y ∧
      Law a Q (c 0) (cirPricingObservedField hT hs (w y)) (cirPricingObservedField hT hs (p y))
        (e y) (J[a,jet[q],r,(c 0),w,p,m,n,e] y) (R y) ∧
      Price Q (J[a,jet[q],r,(c 0),w,p,m,n,e]) R y ∧
      ∀ t : Θ, (R y).map (fun v => v t) = ρ y t

def HasCIRPathCalibration (a : ℝ) (q c : B) (r : W) (Q : Path)
    (e : D →L[ℝ] Param) : Prop :=
  ∀ (w p : D → Space) (ρ : D → Θ → Measure State),
    HasCIRPathObservation hT hs hν hr ξ a q c r Q e w p →
    (∀ᶠ y in 𝓝 0, HasCIRPerturbedTotalTrace hν hr ξ hT a (c 0) Q
      (cirPricingObservedField hT hs (w y)) (cirPricingObservedField hT hs (p y)) (e y) (ρ y)) →
    HasCIRCalibratedPathObservation hT hs hν hr ξ a q c r Q e w p ρ

theorem cirPathCalibration (a : ℝ) (q c : B) (r : W) (Q : Path)
    (e : D →L[ℝ] Param)
    (href : HasCIRPricingReference ν rate Q jet[q] jet[c] r (id : Θ → Θ))
    (hpos : ∀ t ∈ Ioo 0 T, ∀ z, 0 < Q t z)
    {l : ℕ} {C₀ : ℝ} (hc : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ c (l+2) C₀) :
    HasCIRPathCalibration hT hs hν hr ξ a q c r Q e := by
  intro w p ρ h ht
  obtain ⟨m,n,am,an,zm,zn,hj,R,hR⟩ := h
  refine ⟨m,n,am,an,zm,zn,R,?_⟩
  refine (hj.and (hR.and ht)).mono fun y hy => ?_
  exact ⟨hy.1.1,hy.1.2,hy.2.1.1,hy.2.1.2,
    @HasCIRPerturbedTotalTrace.marginal T D iG iS s hT hs ν rate hν hr ξ iF
      a q c r Q e w p m n y href hpos (fun i => cirPricingCovariance_contDiff hc i.val)
      hy.1.1 hy.1.2 (R y) (ρ y) hy.2.1.1 hy.2.2⟩

end DufetelleMath.MathematicalFinance
