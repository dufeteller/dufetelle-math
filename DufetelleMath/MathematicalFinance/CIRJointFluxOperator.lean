/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedJointFlux
import DufetelleMath.MathematicalFinance.CIRVerticalSourceRead

/-! Bounded bilinear action on the full two-weight source of the physical inverse. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "D[" k "]" => (cirJointVarianceDirections T k : Type)
local notation "X[" n "]" => (D[n+1] × D[n+1])
local notation "Y[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "B[" n "]" => @cirPairedFluxJetNorm ν rate T hν hr ι₀ ι₁ n

local notation "δ[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "R[" n "]" => @cirVerticalSourceRead ν rate T hν hr ι₀ ι₁ n
local notation "Q[" n "," dx "]" => @IsCIRPairedJointFlux ν rate T hν hr hT ι₀ ι₁ n dx
local notation "α[" n "," dx "," w "]" => cirJointPairMultiplier (s := n+1) hT dx w
local notation "μ₀" => fun i : ℤ => cirEnergyMeasure ν rate (i : ℝ) true
local notation "τ₀" => volume.restrict (Ioc 0 T)

/-- Both coordinate laws and the bound in the paired norm, including the
extra light order. -/
def HasCIRJointFluxOperator (n : ℕ) (dx : Bool) : Prop :=
  HasDiagonalPairFamily δ[n] Q[n,dx] (2^(n+2))

/-- Diagonal multiplication and multiplication by the price derivatives
are continuous bilinear operations with the same uniform constant. -/
theorem cirPairedFluxJet_jointMultiplier (n : ℕ) (dx : Bool) :
    HasCIRJointFluxOperator hν hr hT n dx := by
  refine hasDiagonalPairFamily_of_reads (μ := μ₀) (τ := τ₀) δ[n] R[n]
    (cirVerticalSourceRead_linear (T := T) hν hr n)
    (cirVerticalSourceRead_ext (T := T) hν hr n)
    α[n,dx,false] α[n,dx,true]
    (cirJointPairMultiplier_linear (s := n+1) hT dx false)
    (cirJointPairMultiplier_linear (s := n+1) hT dx true)
    (by positivity : 0 ≤ (2 : ℝ)^(n+2)) Q[n,dx] ?_
  intro x u
  have h := exists_cirPairedJointFlux hν hr hT n dx x u
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2,h.choose_spec.2.2⟩

end DufetelleMath.MathematicalFinance
