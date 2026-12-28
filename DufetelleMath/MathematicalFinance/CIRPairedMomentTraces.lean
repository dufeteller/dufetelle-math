/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetNormed
import DufetelleMath.MathematicalFinance.CIRUniformScalarBoundedEvaluation
import DufetelleMath.MathematicalFinance.CIRPairedMomentExistence

/-! Bounded linear projection of a paired physical state to a uniform scalar moment. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "γ" => gammaMeasure ν rate
local notation "X[" n "]" => cirPairedEnergyJet hν hr hT.le n
local notation "N[" n "]" => cirPairedEnergyJetStructure hν hr hT.le n
local notation "Y[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "Dates" => Icc (0 : ℝ) T
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "V[" n "," j "," t "," k "," u "]" =>
  (cirEnergyJetCoord hν hr hT.le false (n+1) k j (u).val.1).val.1 t
local notation "M[" j "," h "]" => cirPivotFactorPairing hν hr (j : ℝ) false h

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace
attribute [local instance] scalarUniformAmbientTower scalarUniformGroup scalarUniformNormedSpace scalarUniformModule

private noncomputable abbrev normedJetPair {E : Type} [g : NormedAddCommGroup E] [d : NormedSpace ℝ E] :
    Σ G : NormedAddCommGroup E, @NormedSpace ℝ E _ G.toSeminormedAddCommGroup :=
  ⟨g,d⟩

/-- Normed structure of the target of an order n physical projection. -/
noncomputable abbrev cirScalarMomentStructure (n : ℕ) :=
  @normedJetPair _ (scalarUniformGroup hT.le (s := n+1)) (scalarUniformNormedSpace hT.le (s := n+1))

/-- A fixed date, center and derivative of a scalar moment. -/
noncomputable def cirScalarMomentRead (n : ℕ) (j : ℤ) (t : Dates) (k : Fin (n+1+1)) (u : Y[n]) : W[j] :=
  ((u.val j).val.1 t).val k

/-- Continuous linear realization of the prescribed family of scalar observations.
The two normed structures are passed as dependent pairs. -/
def HasBoundedLinearMomentTraces {X Y ι Θ κ : Type} {W : ι → Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (p : ∀ j, Θ → κ → Y → W j) (a : ∀ j, Θ → κ → X → W j) (K : ℝ) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ S : X →L[ℝ] Y, ‖S‖ ≤ K ∧ ∀ x j t k, p j t k (S x) = a j t k x

/-- The factor pairing of a light pivot coordinate of the two-weight state. -/
noncomputable def cirPairedMomentTrace (n : ℕ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ)
    (j : ℤ) (t : Dates) (k : Fin (n+1+1)) (u : X[n]) : W[j] :=
  M[j,hψ] V[n,j,t,k,u]

/-- A bounded linear operator into the uniform scalar jet with the prescribed
physical moment at every order, date and localization center. -/
def HasCIRPairedMoment (n : ℕ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ) (K : ℝ) : Prop :=
  @HasBoundedLinearMomentTraces _ _ ℤ Dates (Fin (n+1+1)) (fun j => W[j])
    N[n] (cirScalarMomentStructure hT n)
    (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n hψ) K

end DufetelleMath.MathematicalFinance
