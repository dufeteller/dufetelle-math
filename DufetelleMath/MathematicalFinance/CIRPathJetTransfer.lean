/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPricingPathTransfer
import DufetelleMath.MathematicalFinance.CIRPricedJetTransfer
import Foundations.Analysis.ObservedAnalyticPair
import DufetelleMath.MathematicalFinance.CIRPerturbedSignedWitnesses

/-! Transfer to the prices of finite marked products on continuous paths. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

section Observations

variable {W F X Z : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (σ : Σ M : NormedAddCommGroup X, @NormedSpace ℝ X _ M.toSeminormedAddCommGroup)
    (δ : Σ M : NormedAddCommGroup Z, @NormedSpace ℝ Z _ M.toSeminormedAddCommGroup)

private theorem map_observation {P : W → F → X → Z → Z → Prop}
    {H G : (W × F → Z) → (W × F → Z) → Prop}
    (h : HasObservedAnalyticPair σ δ P H)
    (g : ∀ w p, H w p → G w p) : HasObservedAnalyticPair σ δ P G := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  obtain ⟨f,hf,ho⟩ := h
  exact ⟨f,hf,g _ _ ho⟩

end Observations

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "G[" n "]" => cirScalarMomentStructure hT n
local notation "E[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT.le ι₀ ι₁ n
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T

local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)

local notation "Mark[" n "]" => CIRWeakMarket T (n+1)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "L[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "C[" n "]" => (cirFactorDirections T × L[n] × L[n])
local notation "Rel[" n "]" => Mark[n] → C[n] → X[n] → Z[n] → Z[n] → Prop

local notation "Market[" n "]" => (Mark[n] × C[n])
local notation "Coeff[" n "]" => ContinuousLinearMap.snd ℝ Mark[n] C[n]
local notation "j₀" => ((0 : ℤ) : ℝ)
local notation "Obs[" n "," hs "," ξ "]" =>
  @HasCIRPricingObservation T Market[n] _ _ (n+1) hT.le hs ν rate hν hr ξ j₀ (ι₀ 0)

local notation "Fin₀" => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
local notation "Paths[" n "," hs "," ξ "]" =>
  @HasCIRPathObservation T Market[n] _ _ (n+1) hT hs ν rate hν hr ξ Fin₀
local notation "jet[" q "]" => (fun t : Θ => q 0 t.val)
local notation "Path" => (ℝ → ℝ → ℝ)

section ChangeCenter
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {s : ℕ} (hs : 2 ≤ s)
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Param" => (cirFactorDirections T × Dir × Dir)
local notation "Space" => cirPricingFieldSpace hT.le s
local notation "Ref" => HasCIRPricingReference ν rate

omit ι₀ ι₁ in
def HasCIRCentralPathTransfer (a ξ : ℝ) (q c : B) (r : Θ → ℝ → ℝ) (Q : Path)
    (e : D →L[ℝ] Param) (j : ℝ) (i : IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)) : Prop :=
  ∀ w p : D → Space,
    @HasCIRPricingObservation T D _ _ s hT.le hs ν rate hν hr ξ j i a q c r e w p →
      @HasCIRPathObservation T D _ _ s hT hs ν rate hν hr ξ Fin₀ a q c r Q e w p

omit ι₀ ι₁ in
theorem cirCentralPathTransfer (a ξ : ℝ) (q c : B) (r : Θ → ℝ → ℝ) (Q : Path)
    (e : D →L[ℝ] Param) (j : ℝ) (hj : j = 0)
    (i : IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false))
    (href : Ref Q jet[q] jet[c] r (id : Θ → Θ))
    {l : ℕ} {C₀ : ℝ} (hc : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ c (l+2) C₀) :
    HasCIRCentralPathTransfer hν hr hT hs a ξ q c r Q e j i := by
  subst j
  intro w p hx
  have transfer := @cirPricingPathTransfer T D _ _ s hT hs ν rate hν hr ξ Fin₀ a q c r Q e
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`w,`p,`href,`l,`C₀,`hc,`hx].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `transfer) vars
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input at argument {app.getAppNumArgs}"
      | .error (.funExpected _ _ _) => throwError "Expected a function"
      | .error (.other msg) => throwError "{msg}"
      | .error .deterministicTimeout => throwError "Kernel conversion timed out"
      | .error .deepRecursion => throwError "Deep conversion"
      | .error _ => throwError "The application is ill-typed"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The conclusion does not have the requested type"
    return proof

end ChangeCenter

/-- The marked prices are evaluated on a single family of continuous path laws
for the scalar fields of this realization of the calibrated state. -/
def HasCIRPathJetBranch (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (r : Θ → ℝ → ℝ) (Q : Path) (P : Rel[n]) : Prop :=
  @HasObservedAnalyticPair Mark[n] C[n] X[n] Z[n] _ _ _ _ E[n] G[n] P
    (Paths[n,hs,ξ] a q c r Q Coeff[n])

def HasCIRPathJetTransfer (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (r : Θ → ℝ → ℝ) (Q : Path) : Prop :=
  ∀ (P : Rel[n])
    (_href : HasCIRPricingReference ν rate Q jet[q] jet[c] r (id : Θ → Θ))
    {l : ℕ} {C₀ : ℝ} (_hc : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ c (l+2) C₀)
    (_h : HasCIRPricedPerturbedJetBranch hν hr hT n hs a ξ q c r P),
    HasCIRPathJetBranch hν hr hT n hs a ξ q c r Q P

theorem cirPathJetTransfer (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (r : Θ → ℝ → ℝ) (Q : Path) :
    HasCIRPathJetTransfer hν hr hT n hs a ξ q c r Q := by
  intro P href l C₀ hc h
  have lift := @map_observation Mark[n] C[n] X[n] Z[n] _ _ _ _ E[n] G[n]
  let e := Coeff[n]
  let H := Obs[n,hs,ξ] a q c r e
  let G := Paths[n,hs,ξ] a q c r Q e
  have imp := @cirCentralPathTransfer ν rate T hν hr hT Market[n] _ _ (n+1) hs
    a ξ q c r Q e j₀ (Int.cast_zero (R := ℝ)) (ι₀ 0) href l C₀ hc
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`P,`H,`G,`h,`imp].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) vars
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input at argument {app.getAppNumArgs}"
      | .error (.funExpected _ _ _) => throwError "Expected a function"
      | .error (.other msg) => throwError "{msg}"
      | .error .deterministicTimeout => throwError "Kernel conversion timed out"
      | .error .deepRecursion => throwError "Deep conversion"
      | .error _ => throwError "The application is ill-typed"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The conclusion does not have the requested type"
    return proof

end DufetelleMath.MathematicalFinance
