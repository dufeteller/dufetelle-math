/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedAdmissibility
import DufetelleMath.MathematicalFinance.CIRPhysicalProbability

/-! Initial traces and conservation of probability for signed perturbed sources. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace
attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Θ" => Icc (0 : ℝ) T
local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)
local notation "X[" h "," n "]" => @cirPairedEnergyJet ν rate T hν hr h ι₀ ι₁ n
local notation "J[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n

section Initial

variable (hT : 0 ≤ T) (n : ℕ)

local notation "S[" j "," heavy "]" =>
  cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate (j : ℝ) heavy) 0

/-- All continuous time traces start from zero, including the additional
price derivative at the light weight. -/
def HasCIRZeroInitialJet (x : X[hT,n]) : Prop :=
  (∀ (i : Fin ((n+1)+1)) (j : ℤ),
    (cirEnergyJetCoord hν hr hT false (n+1) i j x.val.1).val.1 ⟨0,le_rfl,hT⟩ = 0) ∧
  (∀ (i : Fin (n+1)) (j : ℤ),
    (cirEnergyJetCoord hν hr hT true n i j x.val.2).val.1 ⟨0,le_rfl,hT⟩ = 0)

omit ι₀ ι₁ in
private theorem initialJetCoord (heavy : Bool)
    [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]
    (j : ℤ) {u : cirEnergyJetGraph (ν := ν) (rate := rate) hT heavy j}
    {v : cirJetZeroGraph (T := T) (ν := ν) (rate := rate) heavy j}
    (h : u = cirJetTrace (ν := ν) (rate := rate) hT heavy j v) : u.val.1 ⟨0,le_rfl,hT⟩ = 0 := by
  rw [h]
  exact (zeroTracePivotTrace_spec hT S[j,heavy] v).1

/-- For arbitrary paired fluxes the resolution already supplies the full
zero initial jet. No sign hypothesis on the state enters this step. -/
theorem IsCIRPhysicalStateSolution.initialTrace (P : Eqn) {f : J[n]} {x : X[hT,n]}
    (h : IsCIRPhysicalStateSolution hν hr hT n P f x) : HasCIRZeroInitialJet hν hr hT n x := by
  obtain ⟨_,_,_,_,_,he⟩ := h
  exact ⟨fun i j => initialJetCoord (ν := ν) (rate := rate) hT false j (he.1 i j),
    fun i j => initialJetCoord (ν := ν) (rate := rate) hT true j (he.2 i j)⟩

end Initial

variable (hT : 0 < T) (n : ℕ)

local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => X[hT.le,n]
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "Mark" => CIRWeakMarket T (n+1)
local notation "L" => (cirJointVarianceDirections T (n+1) : Type)
local notation "C" => (cirFactorDirections T × L × L)
local notation "Rel" => Mark → C → X → Z → Z → Prop

section State

variable {hs : 2 ≤ n+1} {a₀ ξ : ℝ} {q c : ℕ → ℝ → ℝ → ℝ} {stationary : Bool} {tol : ℝ}
    {h : CIRWeakMarket T (n+1)}
    {u : cirFactorDirections T × cirJointVarianceDirections T (n+1) × cirJointVarianceDirections T (n+1)}
    {x : @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n}
    {w y : cirScalarBochnerJetDomain hT.le (n+1)}

local notation "Signed[" P "]" =>
  IsCIRSignedPerturbedState hν hr hT n hs a₀ ξ q c P stationary tol h u x w y

/-- Retain the signed flux that solves the physical equation for this very state. -/
theorem IsCIRSignedPerturbedState.solution {P : Eqn} (hsign : Signed[P]) :
    ∃ f : J[n], IsCIRPhysicalStateSolution hν hr hT.le n P f x := by
  refine hsign.elim fun _ h₁ => h₁.elim fun _ h₂ => h₂.elim fun _ h₃ =>
    h₃.elim fun _ h₄ => h₄.elim fun _ h₅ => h₅.elim fun f h₆ => h₆.elim fun _ h₇ =>
    h₇.elim fun _ h₈ => h₈.elim fun _ h₉ => h₉.elim fun _ h₁₀ => h₁₀.elim fun _ he => ?_
  have hinc := he.2.2.2
  have hcal := hinc.2.2.2
  have hsrc := hcal.2.2.2
  have hsol := hsrc.2.2.2
  exact ⟨f,hsol⟩

theorem IsCIRSignedPerturbedState.initialTrace {P : Eqn} (hsign : Signed[P]) :
    HasCIRZeroInitialJet hν hr hT.le n x :=
  (IsCIRSignedPerturbedState.solution hν hr hT n (P := P) (hs := hs) (a₀ := a₀) (ξ := ξ)
    (q := q) (c := c) (stationary := stationary) (tol := tol) (h := h) (u := u)
    (x := x) (w := w) (y := y) hsign).elim fun f hf =>
    IsCIRPhysicalStateSolution.initialTrace hν hr hT.le n P (f := f) (x := x) hf

/-- The order-zero balance tests every signed physical flux. It therefore
applies to the full perturbed current, including the vertical component. -/
theorem IsCIRSignedPerturbedState.probability (p : ℝ → ℝ → ℝ) (P : Eqn)
    (hp : ∀ t : Θ, IsCIRProbabilityReference ν rate (p t.val))
    (hbal : HasCIRMassBalance (ν := ν) (rate := rate) hT ((0 : ℤ) : ℝ) p (P 0))
    (hsign : Signed[P]) (hpos : IsCIRNonnegativeState hν hr hT n x) :
    IsCIRProbabilityState hν hr hT n p x :=
  (IsCIRSignedPerturbedState.solution hν hr hT n (P := P) (hs := hs) (a₀ := a₀) (ξ := ξ)
    (q := q) (c := c) (stationary := stationary) (tol := tol) (h := h) (u := u)
    (x := x) (w := w) (y := y) hsign).elim fun f hf =>
    IsCIRPhysicalStateSolution.probability hν hr hT n p P hp hbal (x := x) (f := f) hf hpos

end State

/-- Keep the same analytic realization and the original observations while
adding the initial product law and probability at every date. -/
theorem HasCIRPerturbedJetBranch.probability (p : ℝ → ℝ → ℝ) (P : Eqn)
    (hp : ∀ t : Θ, IsCIRProbabilityReference ν rate (p t.val))
    (hbal : HasCIRMassBalance (ν := ν) (rate := rate) hT ((0 : ℤ) : ℝ) p (P 0))
    {hs : 2 ≤ n+1} {a₀ ξ : ℝ} {q c : B} {stationary : Bool} {tol : ℝ} {Good : Rel}
    (br : HasCIRPerturbedJetBranch hν hr hT n Good)
    (proj : ∀ h u x w y, Good h u x w y →
      IsCIRSignedPerturbedState hν hr hT n hs a₀ ξ q c P stationary tol h u x w y ∧
        IsCIRNonnegativeState hν hr hT n x) :
    HasCIRPerturbedJetBranch hν hr hT n (fun h u x w y =>
      Good h u x w y ∧ IsCIRProbabilityState hν hr hT n p x) := by
  refine HasCIRPerturbedJetBranch.mono hν hr hT n (P := Good)
    (Q := fun h u x w y => Good h u x w y ∧ IsCIRProbabilityState hν hr hT n p x) br (Eventually.of_forall ?_)
  intro u h x w y hg
  have hh := proj h u x w y hg
  exact ⟨hg,IsCIRSignedPerturbedState.probability hν hr hT n (hs := hs) (a₀ := a₀) (ξ := ξ)
    (q := q) (c := c) (stationary := stationary) (tol := tol) (h := h) (u := u)
    (x := x) (w := w) (y := y) p P hp hbal hh.1 hh.2⟩

end DufetelleMath.MathematicalFinance
