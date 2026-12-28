/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSignedMarketState

/-! Identifying the physical fixed point on the common market ball. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

section
open BanachLSV

variable {X Z Y Ω ι Θ κ : Type} {W : ι → Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Z, @NormedSpace ℝ Z _ G.toSeminormedAddCommGroup)
    (η : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    (D : @PointwiseBanachAlgebraData Z Ω δ.1 δ.2)
    (p : ∀ j, Θ → κ → Z → W j) (a b : ∀ j, Θ → κ → X → W j) (K L : ℝ)
    (R : Z → Z → Y → Prop) (V : Z → Z → X → Y → Prop) (M N : ℝ)
    (U : Y → X → Prop) (H : ℝ) (stationary : Bool) (r d : ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : E → Ω → ℝ) (A ε : ℝ)

/-- The analytic solution identifies every fixed point in the original
state ball, for each market in the closed market ball. -/
theorem HasObservedMarketBranchWith.pin {Good : E → X → Prop}
    (h : HasObservedMarketBranchWith σ δ η D p a b K L R V M N U H stationary r d m A ε Good) :
    ∃ u : E → X, HasObservedMarketBranchWith σ δ η D p a b K L R V M N U H stationary r d m A ε
      (fun w x => Good w x ∧ x = u w) := by
  obtain ⟨P,Q,S,B,T,J,hP,hQ,hS,hB,hT,ep,eq,es,eb,et,hJ,ej,hu,hv,hh⟩ := h
  obtain ⟨u,ha,hsol,hd⟩ := hv
  exact ⟨u,P,Q,S,B,T,J,hP,hQ,hS,hB,hT,ep,eq,es,eb,et,hJ,ej,hu,⟨u,ha,hsol,hd⟩,
    fun w hw x hx he => ⟨hh w hw x hx he,(hsol w hw).2.2 x hx he⟩⟩

end

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "J[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "G[" n "]" => cirScalarMomentStructure hT n
local notation "D[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "E[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT.le ι₀ ι₁ n
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)
local notation "Mark[" n "]" => CIRWeakMarket T (n+1)

private noncomputable abbrev liftPinnedMarket (n : ℕ) (hs : 2 ≤ n+1) (b g c e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (stationary : Bool) (r d ε : ℝ)
    (Good : Mark[n] → X[n] → Prop) :=
  @HasObservedMarketBranchWith.pin X[n] Z[n] J[n] (Θ × ℝ) ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D[n] (@cirScalarPriceTimeAlgebraData T hT.le (n+1) hs) (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n (cirRelativeMarginalScalarMomentProfiles hν hr).1)
    (cirPairedMomentTrace hν hr hT n (cirRelativeFactorScalarMomentProfiles hν hr).1)
    (cirPairedMomentBudget (n+1) 1 (Real.sqrt (ν/(ν-1))))
    (cirPairedMomentBudget (n+1) (Real.sqrt (1+1/ν)) 1)
    (fun z p => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n z p b g c e)
    (fun z p x => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n z p x b g c e) M N
    (@IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n P) H stationary r d
    (CIRWeakMarket T (n+1)) _ _ (@cirWeakMarketValue T (n+1)) (cirMarketAlgebraBudget T (n+1)) ε Good

/-- The same physical solution can be carried through all later predicates
by requiring equality with the selected analytic state on the market ball. -/
theorem HasCIRPhysicalMarketBranchWith.pin (n : ℕ) (hs : 2 ≤ n+1) (b g c e : B) (M N : ℝ)
    (P : Eqn) (H : ℝ) (stationary : Bool) (r d ε : ℝ)
    {Good : Mark[n] → X[n] → Prop}
    (h : HasCIRPhysicalMarketBranchWith hν hr hT n hs b g c e M N P H stationary r d ε Good) :
    ∃ u : Mark[n] → X[n], HasCIRPhysicalMarketBranchWith hν hr hT n hs b g c e M N P H stationary r d ε
      (fun w x => Good w x ∧ x = u w) := by
  have lift := liftPinnedMarket hν hr hT n hs b g c e M N P H stationary r d ε Good
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `h)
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
