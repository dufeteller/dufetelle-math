/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHigherPhysicalInverseSpace
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetNormed

/-! The physical inverse as a bounded map from the paired flux space to the energy space. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- A bounded linear solution map in the prescribed normed structures. -/
def HasBoundedStateSolutionMap {Y X : Type}
    (G : Σ A : NormedAddCommGroup Y, @NormedSpace ℝ Y _ A.toSeminormedAddCommGroup)
    (E : Σ A : NormedAddCommGroup X, @NormedSpace ℝ X _ A.toSeminormedAddCommGroup)
    (R : Y → X → Prop) (B : ℝ) : Prop :=
  letI := G.1
  letI := G.2
  letI := E.1
  letI := E.2
  ∃ S : Y →L[ℝ] X, ‖S‖ ≤ B ∧ ∀ y, R y (S y)

/-- Completeness with the uniform structure of the specified norm. -/
abbrev CompleteNormedState {X : Type}
    (E : Σ A : NormedAddCommGroup X, @NormedSpace ℝ X _ A.toSeminormedAddCommGroup) : Prop :=
  letI := E.1
  CompleteSpace X

private theorem solutionGraphUnique {F₀ F₁ G₀ G₁ Y₀ Y₁ : Type}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    {P : PairedGraphEquation F₀ F₁ G₀ G₁ Y₀ Y₁}
    {B₀ B₁ C₀ C₁ : ℝ} {restrict : F₁ → F₀} {matchesAt : G₀ → G₁ → Prop}
    (U : PairedGraphResolution P B₀ B₁ restrict matchesAt)
    (V : PairedGraphResolution P C₀ C₁ restrict matchesAt) (g : F₁) :
    U.solve g = V.solve g := by
  have e : (U.solve g).1 = (V.solve g).1 :=
    cirPhysicalJet_injective U.invLight
      ((U.light (restrict g) g rfl).trans (V.light (restrict g) g rfl).symm)
  exact Prod.ext e (cirPhysicalJet_injective U.invHeavy
    ((U.heavy g).trans ((congrArg (P.ranked g) e).trans (V.heavy g).symm)))

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (T₀ : ℝ)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

section Duration

local notation "Y[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "G[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT ι₀ ι₁ n
local notation "E[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT ι₀ ι₁ n
local notation "K" => cirJetFluxFamily (T := T) hν hr true
local notation "Z[" b "," j "]" => cirJetZeroGraph (T := T) (ν := ν) (rate := rate) b j
local notation "C[" b "," j "]" => cirJetTrace (ν := ν) (rate := rate) hT b j
local notation "O[" b "," j "," g "]" => cirJetOrbit hν hr b j g
local notation "W[" b "," n "," i "," j "," u "]" => cirEnergyJetCoord hν hr hT b n i j u
local notation "Q" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)
local notation "U[" R "," f "]" => fun j : ℤ => ((R) j).solve (cirJetFluxAt hν hr true f j)

/-- Both time-energy graphs are observed at every center and order, including
the additional light derivative and the continuous time traces. -/
def CIRPhysicalStateCoordinates (n : ℕ) (g : ∀ j : ℤ, Z[false,j] × Z[true,j]) (x : X[n]) : Prop :=
  (∀ (i : Fin ((n+1)+1)) (j : ℤ), W[false,n+1,i,j,x.val.1] =
      C[false,j] (iteratedDeriv i.1 O[false,j,(g j).1] 0)) ∧
  (∀ (i : Fin (n+1)) (j : ℤ), W[true,n,i,j,x.val.2] =
      C[true,j] (iteratedDeriv i.1 O[true,j,(g j).2] 0))

/-- The selected graph resolutions solve the light and ranked heavy equations
simultaneously. The same family supplies the coordinates of every weak derivative. -/
def IsCIRPhysicalStateAtFlux (n : ℕ) (P : Q) (f : K) (x : X[n]) : Prop :=
  ∃ B₀ B₁ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧
    ∃ R : ∀ j, CIRPhysicalJetResolution hν hr (P j) B₀ B₁,
      CIRPhysicalStateCoordinates hν hr hT n U[R,f] x

private theorem physicalStateAtFlux_unique (n : ℕ) (P : Q) (f : K)
    {x x' : X[n]} (hx : IsCIRPhysicalStateAtFlux hν hr hT n P f x)
    (hx' : IsCIRPhysicalStateAtFlux hν hr hT n P f x') : x = x' := by
  obtain ⟨B₀,B₁,_,_,R,e⟩ := hx
  obtain ⟨C₀,C₁,_,_,R',e'⟩ := hx'
  have eq : U[R,f] = U[R',f] :=
    funext fun j => solutionGraphUnique (R j) (R' j) (cirJetFluxAt hν hr true f j)
  have ex := (congrArg (fun z => CIRPhysicalStateCoordinates hν hr hT n z x) eq).mp e
  exact cirTwoWeightTimeEnergyPriceSpace_ext hν hr hT n (u := x) (v := x')
    (fun i j => (ex.1 i j).trans (e'.1 i j).symm)
    (fun i j => (ex.2 i j).trans (e'.2 i j).symm)

/-- On the paired weak source space the heavy flux also fixes the light load
by the canonical restriction present in every graph resolution. -/
def IsCIRPhysicalStateSolution (n : ℕ) (P : Q) (y : Y[n]) (x : X[n]) : Prop :=
  IsCIRPhysicalStateAtFlux hν hr hT n P (@cirPhysicalHeavyInput ν rate T hν hr ι₀ ι₁ n y) x

/-- The physical state is independent of every choice of resolutions and budgets. -/
theorem IsCIRPhysicalStateSolution.unique (n : ℕ) (P : Q) {y : Y[n]} {x x' : X[n]}
    (hx : IsCIRPhysicalStateSolution hν hr hT n P y x)
    (hx' : IsCIRPhysicalStateSolution hν hr hT n P y x') : x = x' :=
  physicalStateAtFlux_unique hν hr hT n P (@cirPhysicalHeavyInput ν rate T hν hr ι₀ ι₁ n y)
    (x := x) (x' := x') hx hx'

/-- The paired input and state have exactly the normed structures used by the physical sources. -/
def HasCIRStateSolutionMap (n : ℕ) (P : Q) (B : ℝ) : Prop :=
  @HasBoundedStateSolutionMap Y[n] X[n] G[n] E[n]
    (IsCIRPhysicalStateSolution hν hr hT n P) B

/-- Completeness in the same norm as the source operators. -/
def IsCompleteCIRPairedEnergyJet (n : ℕ) : Prop := @CompleteNormedState X[n] E[n]

/-- The paired physical energy state is complete for its inherited norm. -/
theorem completeSpace_cirPairedEnergyJet (n : ℕ) : IsCompleteCIRPairedEnergyJet hν hr hT n := by
  have raw := completeSpace_cirTwoWeightTimeEnergyPriceSpace hν hr hT n
  -- The complete inherited uniform structure is unchanged by the state alias.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof ← Lean.Meta.getFVarFromUserName `raw
    let obtained ← Lean.instantiateMVars (← Lean.Meta.inferType proof)
    let target ← Lean.instantiateMVars goal
    unless Lean.Kernel.isDefEqGuarded (← Lean.getEnv) (← Lean.getLCtx) obtained target do
      throwError "The inherited uniform structure has a different type"
    return proof

end Duration

local notation "I" => Icc (0 : ℝ) T₀
local notation "Pₜ" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)

private theorem stateMapsOfInverse (n : ℕ) (P : Pₜ)
    {A : I → Type} [∀ t, NormedAddCommGroup (A t)] [∀ t, NormedSpace ℝ (A t)]
    (f₀ : ∀ t : I, A t → cirJetFluxFamily (T := t.val) hν hr false)
    (f₁ : ∀ t : I, A t → cirJetFluxFamily (T := t.val) hν hr true)
    (h : HasCIRPhysicalJetInverse hν hr T₀ n P (X := A) f₀ f₁) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : I) (ht : 0 ≤ t.val),
      ∃ S : cirJetLinearOperator hν hr ht n (A t),
        cirJetLinearOperatorNorm (X := A t) hν hr ht n S ≤ B ∧
        ∀ y, IsCIRPhysicalStateAtFlux hν hr ht n (P t) (f₁ t y)
          (cirJetLinearOperatorApply (X := A t) hν hr ht n S y) := by
  obtain ⟨B₀,B₁,C,h₀,h₁,hC,R,S,_,hs,_⟩ := h
  refine ⟨Real.sqrt 2 * C, mul_nonneg (Real.sqrt_nonneg _) hC, fun t ht => ?_⟩
  exact ⟨S t ht,(hs t ht).1,fun y => ⟨B₀,B₁,h₀,h₁,R t,(hs t ht).2 y⟩⟩

/-- A common operator budget on all initial intervals, for the original causal inverse.
The selected maps retain both physical orbits and all their time traces. -/
theorem HasCIRHigherPhysicalInverse.stateSolutionMaps (n : ℕ) (P : Pₜ)
    (h : HasCIRHigherPhysicalInverse hν hr T₀ n P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : I) (ht : 0 ≤ t.val),
      HasCIRStateSolutionMap hν hr ht n (P t) B := by
  have raw := @stateMapsOfInverse ν rate hν hr T₀ ι₀ ι₁ n P
    (fun t => ↥(cirTwoWeightFluxPriceSpace (T := t.val) hν hr n))
    (fun t => (@cirPhysicalInputStructure ν rate t.val hν hr ι₀ ι₁ n).1)
    (fun t => (@cirPhysicalInputStructure ν rate t.val hν hr ι₀ ι₁ n).2)
    (fun t => @cirPhysicalLightInput ν rate t.val hν hr ι₀ ι₁ n)
    (fun t => @cirPhysicalHeavyInput ν rate t.val hν hr ι₀ ι₁ n) h
  -- The kernel compares the two presentations of the same submodule norms.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof ← Lean.Meta.getFVarFromUserName `raw
    let obtained ← Lean.instantiateMVars (← Lean.Meta.inferType proof)
    let target ← Lean.instantiateMVars goal
    unless Lean.Kernel.isDefEqGuarded (← Lean.getEnv) (← Lean.getLCtx) obtained target do
      throwError "The inherited solution map has a different type"
    return proof

end DufetelleMath.MathematicalFinance
