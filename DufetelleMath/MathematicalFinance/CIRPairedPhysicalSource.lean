/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedFluxAssembly
import DufetelleMath.MathematicalFinance.CIRPhysicalPivotSource

/-! Simultaneous normalized source in the native domain of the two-weight inverse. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local instance : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)

local notation "γ[" w "]" =>
  (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if w then 1+y else 1))
local notation "H[" w "]" => (Lp ℝ 2 γ[w] : Type)
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "μ[" j "," w "]" => cirEnergyMeasure ν rate j w
local notation "F[" j "," w "]" => (Lp H[w] 2 ω[j] : Type)
local notation "P[" j "," w "]" => (Lp ℝ 2 μ[j,w] : Type)
local notation "S[" j "," w "]" => cirProductPivotSections hν hr j w
local notation "R" => cirFactorFibreRestrictHeavy ν rate

variable [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "X[" b "]" => (∀ i : ℤ, ℕ → Lp F[(i : ℝ),b] 2 τ)
local notation "Y[" b "]" => (∀ i : ℤ, ℕ → Lp P[(i : ℝ),b] 2 τ)
local notation "Z" => (∀ i : ℤ, ℕ → Lp (Lp ℝ 2 ω[(i : ℝ)]) 2 τ)
local notation "W[" n "]" => cirPairedFluxJet (T := T) hν hr n
local notation "G[" b "," n "]" => RealizesCIRFluxPair (T := T) hν hr b n

/-- Two first-order flux expressions are simultaneously represented by one
source in the domain of the physical inverse. -/
def HasCIRPairedPhysicalSource (n : ℕ) (z p : Z) (v : X[false]) (v' : X[true])
    (b c d e : ℕ → ℝ → ℝ → ℝ) (K : ℝ) : Prop :=
  ∃ (U : W[n]) (f₀ g₀ : Y[false]) (f₁ g₁ : Y[true]), cirPairedFluxJetNorm hν hr n U ≤ K ∧
    G[false,n+1] U.val.1 f₀ g₀ ∧ G[true,n] U.val.2 f₁ g₁ ∧
    IsCIRPivotSource hν hr false z v b c f₀ ∧ IsCIRPivotSource hν hr true z v' b c f₁ ∧
    IsCIRPivotSource hν hr false p v d e g₀ ∧ IsCIRPivotSource hν hr true p v' d e g₁

/-- The two components have the combined bound given by the larger sum. -/
theorem hasCIRPairedPhysicalSource_of_pivots {n : ℕ} {z p : Z} {v : X[false]} {v' : X[true]}
    {b c d e : ℕ → ℝ → ℝ → ℝ} {B₀ B₁ C₀ C₁ : ℝ}
    (h : HasCIRTwoWeightPivotSource hν hr z v v' n b c B₀ B₁)
    (h' : HasCIRTwoWeightPivotSource hν hr p v v' n d e C₀ C₁) :
    HasCIRPairedPhysicalSource hν hr n z p v v' b c d e (max (B₀+C₀) (B₁+C₁)) := by
  obtain ⟨f₀,f₁,hf,ef,ef'⟩ := h
  obtain ⟨g₀,g₁,hg,eg,eg'⟩ := h'
  obtain ⟨U,hU,ex,ey⟩ := exists_cirPairedFluxJet_of_pivots hν hr n hf hg
  exact ⟨U,f₀,g₀,f₁,g₁,hU,ex,ey,ef,ef',eg,eg'⟩

end DufetelleMath.MathematicalFinance
