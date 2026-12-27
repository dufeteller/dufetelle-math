/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSignedWitnesses
import DufetelleMath.MathematicalFinance.CIRPerturbedFluxCoordinates
import DufetelleMath.MathematicalFinance.CIRPerturbedMarketRealization

/-! Signed observations of a common analytic realization in the two physical weights. -/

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

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2
local notation "L[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "C[" n "]" => (cirFactorDirections T × L[n] × L[n])
local notation "R[" n "]" => @IsCIRTotalSourceCorrection ν rate T hν hr hT ι₀ ι₁ n
local notation "A[" a₀ "]" => cirNormalizedPriceFactor ν rate a₀
local notation "Read[" n "," x "," j "," t "]" =>
  (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1).val.1 t

private def addScalar {Z : Type} [NormedAddCommGroup Z] (one w : Z) := one + w

/-- The extra currents are evaluated at the full scalar profiles. -/
noncomputable def cirFullScalarProfile (n : ℕ) (hs : 2 ≤ n+1) (w : Z[n]) : Z[n] :=
  @addScalar Z[n] (G[n]).1 (cirScalarAlgebraUnit hT n hs) w

local notation "Pure[" n "," x "," y "," a₀ "," q "," c "]" =>
  P[n] x y (cirConstantCoefficientJet A[a₀]) (cirPriceSourceValueJet A[a₀] q)
    c (cirCovarianceSourceValueJet c q)
local notation "Product[" n "," w "," y "," x "," a₀ "," q "," c "]" =>
  V[n] w y x (cirConstantCoefficientJet A[a₀]) (cirPriceSourceValueJet A[a₀] q)
    c (cirCovarianceSourceValueJet c q)

/-- Moment and flux witnesses for simultaneous market and coefficient changes. -/
def IsCIRSignedPerturbedState (n : ℕ) (hs : 2 ≤ n+1) (a₀ ξ : ℝ) (q c : B)
    (P : Eqn) (stationary : Bool) (tol : ℝ) (h : Mark[n]) (u : C[n]) (x : X[n]) (w y : Z[n]) : Prop :=
  ∃ (m k l v r : Z[n]) (f center pure product rank extra : J[n]),
    (∀ j t i, cirScalarMomentRead hT n j t i m = cirPairedMomentTrace hν hr hT n m₀ j t i x) ∧
    (∀ j t i, cirScalarMomentRead hT n j t i k = cirPairedMomentTrace hν hr hT n m₁ j t i x) ∧
    (∀ j t, ∀ᵐ z : ℝ ∂volume, cirScalarMomentRead hT n j t 0 l z =
      ∫ a, (rate*a/ν)*cirJointVarianceValue u.2.1 t (z,a)*(1 + Read[n,x,j,t] (z,a))
        ∂ProbabilityTheory.gammaMeasure ν rate) ∧
    IsCIRProjectedRankData hT n m k v r ∧ IsCIRIncrementBound hT n w y tol ∧
    IsCIRMarkedCalibration (@cirWeakMarketValue T (n+1) h)
      Eval[hs,m] Eval[hs,k] Eval[hs,l] Eval[hs,w] Eval[hs,y] ∧
    (if stationary then Pure[n,cirScalarAlgebraUnit hT n hs,cirScalarAlgebraUnit hT n hs,a₀,q,c] center
      else IsCIRZeroCenterFlux hν hr n center) ∧
    Pure[n,w,y,a₀,q,c] pure ∧ Product[n,w,y,x,a₀,q,c] product ∧
    Pure[n,v,r,a₀,q,c] rank ∧
    R[n] A[a₀] q c (ξ * Real.sqrt (a₀ * rate / ν)) ξ u
      (cirFullScalarProfile hT n hs w) (cirFullScalarProfile hT n hs y) x extra ∧
    IsCIRPerturbedFluxSum hν hr n f center pure product rank extra ∧ U[n] P f x

private def realizedJet {F E X Z : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Σ M : NormedAddCommGroup X, @NormedSpace ℝ X _ M.toSeminormedAddCommGroup)
    (δ : Σ M : NormedAddCommGroup Z, @NormedSpace ℝ Z _ M.toSeminormedAddCommGroup)
    (Good : F → E → X → Z → Z → Prop) : Prop :=
  letI := σ.1
  letI := σ.2
  letI := δ.1
  letI := δ.2
  ∃ u : F × E → X × Z × Z, IsAnalyticRealization (fun w z => Good w.1 w.2 z.1 z.2.1 z.2.2) u

/-- Analytic dependence of the state and scalar jets with synchronized observations. -/
def HasCIRPerturbedJetBranch (n : ℕ) (Good : Mark[n] → C[n] → X[n] → Z[n] → Z[n] → Prop) : Prop :=
  @realizedJet Mark[n] C[n] X[n] Z[n] _ _ _ _ E[n] G[n] Good

private def radiusBound {X : Type}
    (σ : Σ M : NormedAddCommGroup X, @NormedSpace ℝ X _ M.toSeminormedAddCommGroup)
    (r : ℝ) (x : X) : Prop :=
  letI := σ.1
  ‖x‖ < r

/-- The state lies in the prescribed open ball in the physical norm. -/
def IsCIRStateRadius (n : ℕ) (r : ℝ) (x : X[n]) : Prop :=
  @radiusBound X[n] E[n] r x

theorem HasCIRPerturbedMarketRealization.signed (n : ℕ) (hs : 2 ≤ n+1) (a₀ ξ : ℝ) (q c : B)
    (P : Eqn) (stationary : Bool) (tol : ℝ)
    (sol : HasCIRPerturbedMarketRealization hν hr hT n hs a₀ ξ q c P stationary tol) :
    HasCIRPerturbedJetBranch hν hr hT n (fun h u x w y =>
      IsCIRStateRadius hν hr hT n tol x ∧
      IsCIRSignedPerturbedState hν hr hT n hs a₀ ξ q c P stationary tol h u x w y) := by
  -- Identify the two presentations of the same observations. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof ← Lean.Meta.getFVarFromUserName `sol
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
