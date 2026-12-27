/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVerticalSourceRead
import DufetelleMath.MathematicalFinance.CIRFactorVerticalMultipliers

/-! Identification of a full vertical flux by its heavy order-zero observation. -/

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
local notation "Data[" w "]" =>
  (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 (cirEnergyMeasure ν rate (i : ℝ) w)) 2 τ)
local notation "N[" n "," u "]" => cirPairedEnergyJetNorm hν hr hT n u

/-- All weak derivatives of the normalized current on the total state,
specified for a given physical realization. -/
def IsCIRVerticalSource (n : ℕ) (ξ : ℝ) (p : D) (u : X[n]) (U : Y[n]) (B : ℝ) : Prop :=
  ∃ (f : Data[false]) (g : Data[true]), cirPairedFluxJetNorm hν hr n U ≤ B ∧
    RealizesCIRFluxPair hν hr false (n+1) U.val.1 0 f ∧
    RealizesCIRFluxPair hν hr true n U.val.2 0 g ∧
    IsCIRTotalVerticalJet hν hr hT false (n+1) u.val.1 f M[ξ,p] ∧
    IsCIRTotalVerticalJet hν hr hT true n u.val.2 g M[ξ,p]

local notation "S[" n "," ξ "]" => IsCIRVerticalSource hν hr hT n ξ

theorem exists_cirVerticalSource (n : ℕ) (ξ : ℝ) (p : D) (u : X[n]) :
    ∃ U, S[n,ξ] p u U (K[ξ,‖p‖]*(Real.sqrt T * cirFactorReferenceSize ν rate + N[n,u])) := by
  have h := cirFactorDirections_spec p
  exact exists_cirTotalVerticalFlux hν hr hT n u ξ h.1 h.2.1 h.2.2.1 h.2.2.2.1

theorem exists_cirVerticalSource_unit (n : ℕ) (p : D) (u : X[n]) :
    ∃ U, (‖p‖ ≤ 1 → cirPairedFluxJetNorm hν hr n U ≤
      cirTotalVerticalFluxConstant ν rate 1 * ‖p‖ * (Real.sqrt T + N[n,u])) ∧
      ∃ B, S[n,1] p u U B := by
  by_cases hs : ‖p‖ ≤ 1
  · have h := cirFactorDirections_spec p
    have H₀ := exists_cirTotalVerticalFlux_small hν hr hT n u 1 h.1 h.2.1 h.2.2.1 h.2.2.2.1 hs
    exact H₀.elim fun U hU => ⟨U,fun _ => hU.choose_spec.choose_spec.1,_,hU⟩
  · exact (exists_cirVerticalSource hν hr hT n 1 p u).elim fun U hU =>
      ⟨U,fun he => (hs he).elim,_,hU⟩

theorem IsCIRVerticalSource.heavyRead {n : ℕ} {ξ : ℝ} {p : D} {u : X[n]} {U : Y[n]}
    {B : ℝ} (h : S[n,ξ] p u U B) (i : ℤ) :
    HasVerticalPairField (R[n] i U) fun t z =>
      M[ξ,p] t z (1 + L[n,0] i u t z) (L[n,2] i u t z) := by
  let g := h.choose_spec.choose
  have hg := h.choose_spec.choose_spec
  have he : R[n] i U = bochnerPair (0 : P[i]) (g i 0) := hg.2.2.1 i 0
  rw [he]
  apply HasVerticalPairField.of_pair
  have h₀ : ∀ᵐ t ∂τ, L[n,0] i u t = A[i,0] (Z[n,i,u] t) :=
    (A[i,0]).coeFn_compLpL Z[n,i,u]
  have h₂ : ∀ᵐ t ∂τ, L[n,2] i u t = A[i,2] (Z[n,i,u] t) :=
    (A[i,2]).coeFn_compLpL Z[n,i,u]
  refine ((h₀.and h₂).and (hg.2.2.2.2 i 0)).mono fun t ht => ?_
  rw [ht.1.1,ht.1.2]
  exact ht.2

/-- The order-zero pair uses the linear multipliers with the transformed
volatility, at almost every date of each band. -/
theorem IsCIRVerticalSource.read {n : ℕ} {ξ : ℝ} {p : D} {u : X[n]} {U : Y[n]}
    {B : ℝ} (h : S[n,ξ] p u U B) :
    HasVerticalRead (μ := fun i : ℤ => μ[i]) («τ» := τ) (R[n])
      (cirFactorStateMultiplier hT ν rate) (cirFactorGradientMultiplier hT)
      (L[n,0]) (L[n,2]) (cirFactorSquare ξ p) u U := by
  intro i
  refine (IsCIRVerticalSource.heavyRead hν hr hT h i).congr (ae_of_all _ fun t => ?_)
  exact (cirEnergyMeasure_ae_factor_pos (rate := rate) hν (i : ℝ) true).mono fun z hz =>
    cirVerticalCurrentValue_eq_multipliers hT ν rate ξ p t z hz _ _

end DufetelleMath.MathematicalFinance
