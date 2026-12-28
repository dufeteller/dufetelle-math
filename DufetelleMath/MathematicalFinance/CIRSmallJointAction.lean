/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRJointActionField

/-! Small joint action at the full scalar profiles. -/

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

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ) (j : ℤ)

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ" => cirEnergyMeasure ν rate (j : ℝ) false
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n

local notation "A" => cirNormalizedPriceFactor ν rate a

local notation "F[" U "]" => cirFluxJetCoord hν hr false (n+1) (U).val.1 0 j
local notation "G[" x "]" => (cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1).val.2
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ i

local notation "Dir" => (cirJointVarianceDirections T (n+1) : Type)
local notation "JAct" => @IsCIRJointSourceAction ν rate T hν hr hT ι₀ ι₁ n A q c
local notation "Pair" => cirLocalDivergencePair hν hr (j : ℝ)
local notation "Full[" hs "," w "]" => cirFullScalarProfile hT n hs w

/-- Uniformity in the state and the band. Only the scalar increments
are constrained by a fixed unit tolerance. -/
def HasCIRSmallJointAction (hs : 2 ≤ n+1) (ε : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (m : Dir × Dir) (w p : Z) (x : X) (f : J),
    ‖m‖ ≤ δ → IsCIRIncrementBound hT n w p (cirIncrementJetTolerance 1) →
    JAct m Full[hs,w] Full[hs,p] x f → ∀ i : ℤ, HasCIRJointActionField hν hr hT n i ε x f

theorem cirJointSourceAction_small (hs : 2 ≤ n+1) {Q C ε : ℝ}
    (hq : IsCIRBoundedPriceJet τ q (n+1) Q) (hc : IsCIRBoundedPriceJet τ c (n+2) C)
    (hε : 0 < ε) : HasCIRSmallJointAction hν hr hT n a q c hs ε := by
  have base := cirJointSourceAction_bounded hν hr hT n a q c hs hq hc hε
  refine base.elim fun δ hδ => ⟨δ,hδ.1,?_⟩
  intro m w p x f hm hwp h
  have lift := hδ.2 m
  let v := Full[hs,w]
  let r := Full[hs,p]
  have bound := cirFullScalarProfile_bounds hT n hs w p hwp
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`v,`r,`x,`f,`hm,`bound,`h].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
