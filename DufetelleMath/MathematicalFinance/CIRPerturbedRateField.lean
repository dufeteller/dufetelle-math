/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedRateIdentity
import DufetelleMath.MathematicalFinance.CIRPerturbedAdmissibility
import DufetelleMath.MathematicalFinance.CIRMarkedProjection

/-! Identification of the generator throughout the factor half-plane. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T

local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2
local notation "Law[" n "," p "," x "]" => cirPhysicalStateLaw hν hr hT n p x

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "Dir[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "C[" n "]" => (cirFactorDirections T × Dir[n] × Dir[n])

local notation "Mark[" n "]" => CIRWeakMarket T (n+1)

/-- The scaled base correlation and the additive correction use the
same volatility normalization. This definition includes the boundary. -/
def IsCIRPerturbedRateField (ν rate a ξ : ℝ) (c : ℝ → ℝ → ℝ) (ρ : Θ → ℝ → ℝ)
    (w y : Θ × ℝ → ℝ) (eb es : Θ → ℝ → ℝ) (ev eρ : Θ → ℝ × ℝ → ℝ) : Prop :=
  ∀ (t : Θ) (z : ℝ × ℝ), 0 ≤ z.2 →
    let σ := cirMarkedPriceVolatility ν rate a y ev t z
    let η := cirPerturbedFactorVolatility ξ es t z.2
    let V := cirMarkedPriceVariance ν rate a w ev t z
    let C := cirPerturbedMarketCovariance c (ξ*Real.sqrt (a*rate/ν)) y es ev eρ t z
    let D := cirPerturbedFactorVariance ξ es t z.2
    V = σ^2 ∧ C = (ρ t z.1 + eρ t z)*σ*η ∧ D = η^2 ∧
      cirPerturbedFactorDrift ν rate ξ eb t z.2 =
        (ξ^2*rate/2)*(ν/rate-z.2) + (1+z.2)*eb t z.2 ∧
      (0 < z.2 → 0 < σ ∧ 0 < η ∧ 0 < V*D-C^2)

/-- The covariance matrix is strictly positive definite at every
positive factor value along the projected branch. -/
def HasCIRPerturbedRates (ν rate a ξ : ℝ) (n : ℕ) (hs : 2 ≤ n+1)
    (c : ℝ → ℝ → ℝ) (ρ : Θ → ℝ → ℝ) (u : C[n]) (w y : Z[n]) : Prop :=
  IsCIRPerturbedRateField ν rate a ξ c ρ Eval[hs,w] Eval[hs,y]
    (cirFactorDirectionB u.1) (cirFactorDirectionE u.1)
    (cirJointVarianceValue u.2.1) (cirJointVarianceValue u.2.2)

theorem HasCIRMarkedProjection.rates (n : ℕ) (hs : 2 ≤ n+1) (a ξ r δ : ℝ)
    (c p : ℝ → ℝ → ℝ) (ρ : Θ → ℝ → ℝ)
    (h : Mark[n]) (u : C[n]) (x : X[n]) (w y : Z[n])
    (ha : 0 < a) (hc : ∀ t : Θ, ∀ x, |ρ t x| ≤ r ∧ c t.val x = ξ*Real.sqrt (a*rate/ν)*ρ t x)
    (hball : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ)
    (hu : @IsCIRAdmissiblePerturbation T ν rate ξ r δ n u)
    (hp : HasCIRMarkedProjection hν hr hT n hs a p h u.2.1 x w y) :
    HasCIRPerturbedRates hT ν rate a ξ n hs c ρ u w y := by
  have he := hp.2.choose_spec.choose_spec.choose_spec.1.2.2.2
  intro t z hz
  exact he.perturbedRates hν hr ha t z hz (hc t z.1).2 hball
    (hu.2 t z.1 z.2 (ρ t z.1) hz (hc t z.1).1)

end DufetelleMath.MathematicalFinance
