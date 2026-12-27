/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCalibratedPathObservation
import DufetelleMath.MathematicalFinance.CIRPathJetTransfer
import DufetelleMath.MathematicalFinance.CIRSignedPerturbedTrace

/-! Preserve the analytic state when identifying its marginals with path evaluations. -/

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

/-- Keep the state map as well as both scalar fields in the observation. -/
def HasCIRObservedState (P : W → F → X → Z → Z → Prop)
    (K : (W × F → X) → (W × F → Z) → (W × F → Z) → Prop) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ f : W × F → X × Z × Z,
    IsAnalyticRealization (fun w z => P w.1 w.2 z.1 z.2.1 z.2.2) f ∧
    K (fun w => (f w).1) (fun w => (f w).2.1) (fun w => (f w).2.2)

private theorem observe_state (P : W → F → X → Z → Z → Prop)
    (H : (W × F → Z) → (W × F → Z) → Prop)
    (K : (W × F → X) → (W × F → Z) → (W × F → Z) → Prop)
    (U : F → X → Z → Z → Prop)
    (h : HasObservedAnalyticPair σ δ P H)
    (k : ∀ a b x w p, P a b x w p → U b x w p)
    (g : ∀ (w p : W × F → Z) (x : W × F → X), H w p →
      (∀ᶠ y in 𝓝 0, U y.2 (x y) (w y) (p y)) → K x w p) :
    HasCIRObservedState σ δ P K := by
  let := σ.1
  let := σ.2
  let := δ.1
  let := δ.2
  obtain ⟨f,hf,ho⟩ := h
  refine ⟨f,hf,g _ _ _ ho ?_⟩
  obtain ⟨_,s,_,hs,_,_,_,hp,_⟩ := hf
  exact (eventually_mem_set.mpr (Metric.closedBall_mem_nhds _ hs)).mono fun y hy =>
    k _ _ _ _ _ (hp y hy)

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

local notation "Mark[" n "]" => CIRWeakMarket T (n+1)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "L[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "C[" n "]" => (cirFactorDirections T × L[n] × L[n])
local notation "Rel[" n "]" => Mark[n] → C[n] → X[n] → Z[n] → Z[n] → Prop

local notation "Market[" n "]" => (Mark[n] × C[n])
local notation "Coeff[" n "]" => ContinuousLinearMap.snd ℝ Mark[n] C[n]

local notation "Fin₀" => cirEnergyMeasure_locallyFinite (zero_lt_one.trans hν) hr 0 false
local notation "Paths[" n "," hs "," ξ "]" =>
  @HasCIRPathObservation T Market[n] _ _ (n+1) hT hs ν rate hν hr ξ Fin₀
local notation "jet[" q "]" => (fun t : Θ => q 0 t.val)
local notation "Path" => (ℝ → ℝ → ℝ)

local notation "Cal[" n "," hs "," ξ "]" =>
  @HasCIRCalibratedPathObservation T Market[n] _ _ (n+1) hT hs ν rate hν hr ξ Fin₀
local notation "Law[" n "," Q "]" => cirPhysicalStateLaw hν hr hT n Q

/-- The state condition needed for the marginal identity at a single parameter. -/
def IsCIRJetTotalTrace (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ) (c : B) (Q : Path)
    (u : C[n]) (x : X[n]) (w p : Z[n]) : Prop :=
  HasCIRPerturbedTotalTrace hν hr ξ hT a (c 0) Q
    (cirPricingObservedField hT hs w) (cirPricingObservedField hT hs p) u (Law[n,Q] x)

/-- A single analytic state and one family of laws giving all its marginals
as well as the prices on every finite grid of signed marks. -/
def HasCIRCalibratedJetBranch (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (r : Θ → ℝ → ℝ) (Q : Path) (P : Rel[n]) : Prop :=
  @HasCIRObservedState Mark[n] C[n] X[n] Z[n] _ _ _ _ E[n] G[n] P
    (fun x w p => Cal[n,hs,ξ] a q c r Q Coeff[n] w p (fun y => Law[n,Q] (x y)))

def HasCIRCalibratedJetTransfer (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (r : Θ → ℝ → ℝ) (Q : Path) : Prop :=
  ∀ (P : Rel[n])
    (_href : HasCIRPricingReference ν rate Q jet[q] jet[c] r (id : Θ → Θ))
    (_hpos : ∀ t ∈ Ioo 0 T, ∀ z, 0 < Q t z)
    {l : ℕ} {C₀ : ℝ} (_hc : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ c (l+2) C₀)
    (_k : ∀ h u x w p, P h u x w p → IsCIRJetTotalTrace hν hr hT n hs a ξ c Q u x w p)
    (_h : HasCIRPathJetBranch hν hr hT n hs a ξ q c r Q P),
    HasCIRCalibratedJetBranch hν hr hT n hs a ξ q c r Q P

theorem cirCalibratedJetTransfer (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (r : Θ → ℝ → ℝ) (Q : Path) :
    HasCIRCalibratedJetTransfer hν hr hT n hs a ξ q c r Q := by
  intro P href hpos l C₀ hc k h
  have lift := @observe_state Mark[n] C[n] X[n] Z[n] _ _ _ _ E[n] G[n]
  let e := Coeff[n]
  let H := Paths[n,hs,ξ] a q c r Q e
  let K := fun (x : Market[n] → X[n]) (w p : Market[n] → Z[n]) =>
    Cal[n,hs,ξ] a q c r Q e w p (fun y => Law[n,Q] (x y))
  let U := IsCIRJetTotalTrace hν hr hT n hs a ξ c Q
  have imp := @cirPathCalibration T Market[n] _ _ (n+1) hT hs ν rate hν hr ξ Fin₀
    a q c r Q e href hpos l C₀ hc
  have g (w p : Market[n] → Z[n]) (x : Market[n] → X[n]) := imp w p (fun y => Law[n,Q] (x y))
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`P,`H,`K,`U,`h,`k,`g].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
