/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalFrozenBranch
import DufetelleMath.MathematicalFinance.CIRObservedResetBranch

/-! Reset prices on the original market ball. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis BanachLSV

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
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

local notation "P[" n "]" => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "V[" n "]" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Mark[" n "]" => CIRWeakMarket T (n+1)
local notation "U[" n "]" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "D₀[" n "," hs "]" => @cirScalarPriceTimeAlgebraData T hT.le (n+1) hs
local notation "m₀" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "m₁" => (cirRelativeFactorScalarMomentProfiles hν hr).1

local notation "I" => Icc (0 : ℝ) T₀
local notation "j₀" => ((0 : ℤ) : ℝ)

/-- Actual state and observed scalar increments, with a weak solution, signed adjoints
and threshold reset puts on the same open physical market ball. -/
def HasCIRPhysicalResetBranch (n : ℕ) (hs : 2 ≤ n+1)
    (ε tol : ℝ) (Good : Mark[n] → X[n] → Prop) (a ξ : ℝ) (Q : ℝ → ℝ → ℝ)
    (q c r : I → ℝ → ℝ) (incl : Θ → I) : Prop :=
  @HasObservedResetBranch ν rate T T₀ hν hr hT ξ j₀ (ι₀ 0)
    X[n] Z[n] ℤ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D₀[n,hs] (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n m₀) (cirPairedMomentTrace hν hr hT n m₁)
    (Mark[n]) _ _ (@cirWeakMarketValue T (n+1)) ε Good
    (cirPhysicalStateLaw hν hr hT n Q) Q tol a q c r incl

theorem HasCIRPhysicalFrozenBranch.reset (n : ℕ) (hs : 2 ≤ n+1)
    (ε : ℝ) (Good : Mark[n] → X[n] → Prop) (a ξ : ℝ) (Q : ℝ → ℝ → ℝ)
    (q c r : I → ℝ → ℝ) (incl : Θ → I) {η U C N k β : ℝ}
    (hi : Measurable incl) (hk : 0 < k) (hβ : 0 ≤ β)
    (href : HasCIRFrozenBand hν hr ξ j₀ a q c r U C N k β)
    (htol : IsCIRLightTolerance hν hr ξ j₀ a U C k η)
    (hq : IsCIRRegularReference ν rate T Q)
    (hb : HasCIRPhysicalFrozenBranch hν hr hT n hs ε (cirIncrementJetTolerance η) Good a ξ Q q c r incl) :
    HasCIRPhysicalResetBranch hν hr hT n hs ε (cirIncrementJetTolerance η) Good a ξ Q q c r incl := by
  have lift := @HasObservedFrozenBranch.reset ν rate T T₀ hν hr hT ξ j₀ (ι₀ 0)
    X[n] Z[n] ℤ (Fin (n+1+1)) (fun j => W[j])
    E[n] G[n] D₀[n,hs] (cirScalarMomentRead hT n)
    (cirPairedMomentTrace hν hr hT n m₀) (cirPairedMomentTrace hν hr hT n m₁)
    (Mark[n]) _ _ (@cirWeakMarketValue T (n+1)) ε Good
    (cirPhysicalStateLaw hν hr hT n Q) Q a q c r incl η U C N k β
    Int.cast_zero hi hk hβ href htol hq
  have hf := cirScalarAlgebra_frozenData hT n hs (cirEnergyMeasure ν rate j₀ false)
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp2 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `hf)
      (← Lean.Meta.getFVarFromUserName `hb)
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
