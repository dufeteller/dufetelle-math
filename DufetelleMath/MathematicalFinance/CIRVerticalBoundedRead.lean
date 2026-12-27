/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVerticalSourceValues

/-! Joint analytic dependence of the vertical factor source on both physical weights. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "]" => cirEnergyMeasure ν rate (i : ℝ) true
local notation "H[" i "]" => (Lp ℝ 2 μ[i] : Type)
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate μ[i] : Type)
local notation "P[" i "]" => (Lp H[i] 2 τ : Type)
local notation "W[" i "]" => (Lp (H[i] × H[i]) 2 τ : Type)
local notation "A[" i "," d "]" => @cirClosedEnergyGraph_component ν rate μ[i] (ι₁ i) d
local notation "D" => cirFactorDirections T
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT ι₀ ι₁ n
local notation "Y[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "σ[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT ι₀ ι₁ n
local notation "δ[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "Z[" n "," i "," u "]" => (cirEnergyJetCoord hν hr hT true n 0 i (u).val.2).val.2
local notation "K[" ξ "," ε "]" => cirFactorCurrentBound ν rate ξ ε
local notation "M[" ξ "," p "]" =>
  cirVerticalCurrentValue ν rate hT ξ (cirFactorDirectionE p) (cirFactorDirectionB p)

local notation "R[" n "]" => @cirVerticalSourceRead ν rate T hν hr ι₀ ι₁ n
local notation "L[" n "," d "]" => @cirVerticalStateRead ν rate T hν hr hT ι₀ ι₁ n d
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u
local notation "S[" n "," ξ "]" => IsCIRVerticalSource hν hr hT n ξ
local notation "a" => cirFactorStateMultiplier hT ν rate
local notation "b" => cirFactorGradientMultiplier hT
local notation "C₀" => cirTotalVerticalFluxConstant ν rate 1
local notation "VRead[" n "]" =>
  @HasVerticalRead (ℝ × ℝ) ℤ D X[n] Y[n] _ (fun i : ℤ => μ[i]) τ (R[n]) a b (L[n,0]) (L[n,2])

/-- The full source specification retains the explicit order-independent bound
and all the realized price derivatives, on the given Bochner representative. -/
def IsCIRBoundedVerticalSource (n : ℕ) (ξ : ℝ) (p : D) (u : X[n]) (U : Y[n]) : Prop :=
  S[n,ξ] p u U (K[ξ,‖p‖]*(Real.sqrt T * cirFactorReferenceSize ν rate + N[n,u]))

local notation "Q[" n "," ξ "]" => IsCIRBoundedVerticalSource hν hr hT n ξ

omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)] in
include hν hr in
theorem cirTotalVerticalFluxConstant_nonneg (ξ : ℝ) :
    0 ≤ cirTotalVerticalFluxConstant ν rate ξ := by
  unfold cirTotalVerticalFluxConstant cirPerturbedVerticalFluxConstant
  have hn := zero_lt_one.trans hν
  positivity

theorem exists_cirVerticalUnitRead (n : ℕ) (p : D) (u : X[n]) :
    ∃ U, (‖p‖ ≤ 1 → cirPairedFluxJetNorm hν hr n U ≤
      C₀ * ‖p‖ * (Real.sqrt T + N[n,u])) ∧ VRead[n] (cirFactorSquare 1 p) u U := by
  have hu := exists_cirVerticalSource_unit hν hr hT n p u
  exact ⟨hu.choose,hu.choose_spec.1,IsCIRVerticalSource.read hν hr hT hu.choose_spec.2.choose_spec⟩

theorem exists_cirVerticalFullRead (n : ℕ) (ξ : ℝ) (p : D) (u : X[n]) :
    ∃ U, Q[n,ξ] p u U ∧ VRead[n] (cirFactorSquare ξ p) u U := by
  have hu := exists_cirVerticalSource hν hr hT n ξ p u
  exact ⟨hu.choose,hu.choose_spec,IsCIRVerticalSource.read hν hr hT hu.choose_spec⟩

/-- The state and volatility-drift variables enter jointly analytically,
and the analytic map still realizes every weak price coordinate. -/
def HasCIRAnalyticVerticalFlux (n : ℕ) (ξ : ℝ) : Prop :=
  @HasAnalyticVerticalFamily D X[n] Y[n] _ _ σ[n] δ[n] (cirFactorSquare ξ)
    Q[n,ξ] C₀ (Real.sqrt T)

end DufetelleMath.MathematicalFinance
