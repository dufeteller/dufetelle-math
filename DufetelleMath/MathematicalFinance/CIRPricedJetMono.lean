import Foundations.Analysis.ObservedAnalyticPairMono
import DufetelleMath.MathematicalFinance.CIRPricedJetTransfer

/-! Keep the physical price adjoint while adding new observations to the state. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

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

/-- Restricting the coefficient neighborhood preserves the joint price
profiles and the adjoint attached to the original state. -/
theorem HasCIRPricedPerturbedJetBranch.mono (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (r : Θ → ℝ → ℝ) {P Q : Rel[n]}
    (hp : HasCIRPricedPerturbedJetBranch hν hr hT n hs a ξ q c r P)
    (h : ∀ᶠ u in 𝓝 (0 : C[n]), ∀ w x b d, P w u x b d → Q w u x b d) :
    HasCIRPricedPerturbedJetBranch hν hr hT n hs a ξ q c r Q := by
  let H := Obs[n,hs,ξ] a q c r Coeff[n]
  have lift := @HasObservedAnalyticPair.mono Mark[n] C[n] X[n] Z[n] _ _ _ _ E[n] G[n]
    (completeSpace_cirPairedEnergyJet hν hr hT.le n)
    (completeSpace_cirUniformScalarPriceTimeSpace hT.le (n+1))
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`P,`Q,`H,`hp,`h].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
