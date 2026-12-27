/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedPriceMarginal
import DufetelleMath.MathematicalFinance.CIRPerturbedGenerator
import DufetelleMath.MathematicalFinance.CIRPerturbedStateForward

/-! Projecting the physical solution without changing its state or market. -/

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

/-- The price equation at all dates for the original market input. -/
def IsCIRPerturbedStateMarginal (n : ℕ) (a : ℝ) (p : ℝ → ℝ → ℝ)
    (h : Mark[n]) (x : X[n]) : Prop :=
  IsCIRPriceForwardEquation hT a (cirWeakMarketValue h) (fun t => (Law[n,p,x] t).map Prod.fst)

theorem IsCIRPerturbedStateForward.marginal (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (c : ℕ → ℝ → ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (h : Mark[n]) (u : C[n]) (x : X[n]) (w y : Z[n])
    (hf : IsCIRPerturbedStateForward hν hr hT n a c hs ξ p u x w y)
    (hg : HasCIRPerturbedGenerator hν hr hT n hs a ξ (c 0) p u x w y)
    (hp : HasCIRMarkedProjection hν hr hT n hs a p h u.2.1 x w y) :
    IsCIRPerturbedStateMarginal hν hr hT n a p h x := by
  refine hp.2.elim fun m h₁ => h₁.elim fun k h₂ => h₂.elim fun l hl => ?_
  refine IsCIRPerturbedForwardEquation.marginal hT (ν := ν) (rate := rate) (a := a)
    (ξ := ξ) (c := c 0) (w := Eval[hs,w]) (p := Eval[hs,y]) (e := u) (ρ := Law[n,p,x])
    hf hg p (cirWeakMarketValue h) Eval[hs,m] ?_ (fun t => (hl.2 t).2)
  exact fun t => (weakMarketRepresentative (n+1+1) 0 (h t)).continuous

end DufetelleMath.MathematicalFinance
