/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSignedMarketState

/-! Unscaled witnesses in the physical graph and their calibration identities. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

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

local notation "P[" n "]" => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "V[" n "]" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Mark[" n "]" => CIRWeakMarket T (n+1)
local notation "U[" n "]" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "D₀[" n "," hs "]" => @cirScalarPriceTimeAlgebraData T hT.le (n+1) hs
local notation "m₀" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "m₁" => (cirRelativeFactorScalarMomentProfiles hν hr).1

/-- The zero center in the paired physical input space. -/
def IsCIRZeroCenterFlux (n : ℕ) (f : J[n]) : Prop :=
  letI := (D[n]).1
  f = 0

/-- Maximum of the two unscaled scalar jet norms. -/
def IsCIRIncrementBound (n : ℕ) (w y : Z[n]) (tol : ℝ) : Prop :=
  max (cirScalarTimeJetNorm (s := n+1) hT.le w) (cirScalarTimeJetNorm (s := n+1) hT.le y) ≤ tol

local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2

/-- The scalar data are observed on every trace. The two multipliers and
the signed input are those used for the very same physical solution. -/
def HasCIRSignedWitnesses (n : ℕ) (hs : 2 ≤ n+1) (b g c e : B)
    (P : Eqn) (stationary : Bool) (tol : ℝ) (h : Mark[n]) (x : X[n]) : Prop :=
  ∃ (m k v r w y : Z[n]) (f center pure product rank : J[n]),
    (∀ j t i, cirScalarMomentRead hT n j t i m = cirPairedMomentTrace hν hr hT n m₀ j t i x) ∧
    (∀ j t i, cirScalarMomentRead hT n j t i k = cirPairedMomentTrace hν hr hT n m₁ j t i x) ∧
    IsCIRProjectedRankData hT n m k v r ∧ IsCIRIncrementBound hT n w y tol ∧
    IsCIRRelativeCalibration (@cirWeakMarketValue T (n+1) h) Eval[hs,m] Eval[hs,k] Eval[hs,w] Eval[hs,y] ∧
    (if stationary then P[n] (cirScalarAlgebraUnit hT n hs) (cirScalarAlgebraUnit hT n hs)
      b g c e center else IsCIRZeroCenterFlux hν hr n center) ∧
    P[n] w y b g c e pure ∧ V[n] w y x b g c e product ∧ P[n] v r b g c e rank ∧
    IsCIRSignedFluxSum hν hr n f center pure product rank ∧ U[n] P f x

theorem IsCIRSignedMarketState.witnesses (n : ℕ) (hs : 2 ≤ n+1) (b g c e : B)
    (P : Eqn) (stationary : Bool) (tol : ℝ) (h : Mark[n]) (x : X[n])
    (state : IsCIRSignedMarketState hν hr hT n hs b g c e P stationary tol h x) :
    HasCIRSignedWitnesses hν hr hT n hs b g c e P stationary tol h x := by
  -- Identify the two presentations of the same observations. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof ← Lean.Meta.getFVarFromUserName `state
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
