/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinkedState
import DufetelleMath.MathematicalFinance.CIRForwardJointBranch

/-! Marginals of the price law with additional properties of the market state. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open BanachLSV

attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace

open DufetelleMath.Analysis

variable {ν rate T T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (a : ℝ) (q c : ℕ → ℝ → ℝ → ℝ)

local notation "Θ" => Icc (0 : ℝ) T
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "A" => cirNormalizedPriceFactor ν rate a
local notation "D" => cirPriceSourceValueJet A q
local notation "E" => cirCovarianceSourceValueJet c q

local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i : ℝ) T)
local notation "Mark" => CIRWeakMarket T (n+1)

local notation "Pure" => cirPairedPureSourceBudget hν hr n A
local notation "ProdBound" => cirPairedPhysicalSourceBudget ν rate n A
local notation "B₀" => cirConstantCoefficientJet A

local notation "I" => Icc (0 : ℝ) T₀
local notation "j₀" => ((0 : ℤ) : ℝ)

theorem HasCIRPhysicalInteriorBranch.forwardJoint (hs : 2 ≤ n+1) (R : Eqn) (stationary : Bool)
    (ε tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (r : I → ℝ → ℝ) (incl : Θ → I)
    {Q C : ℝ} (hq : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) q (n+1) Q)
    (hc : IsCIRBoundedPriceJet (volume.restrict (Ioc 0 T)) c (n+2) C)
    (hrf : HasCIRMovingLightReference hν hr ξ j₀ a q c stationary p (R 0))
    (hp : IsCIRRegularReference ν rate T p)
    (hpos : ∀ t ∈ Ioo 0 T, ∀ z, 0 < p t z)
    (hi : ∀ t, (incl t).val = t.val)
    (href : HasCIRPricingReference ν rate p (fun t => q 0 t.val) (fun t => c 0 t.val) r incl)
    (Good : Mark → X → Prop)
    (hg : ∀ h x, Good h x → IsCIRForwardMarketState hν hr hT n a q c hs R stationary tol p ξ h x)
    (hb : HasCIRPhysicalInteriorBranch hν hr hT n hs ε tol Good a ξ p
      (fun t : I => q 0 t.val) (fun t => c 0 t.val) r incl) :
    HasCIRPhysicalJointBranch hν hr hT n hs ε tol Good a ξ p
      (fun t : I => q 0 t.val) (fun t => c 0 t.val) r incl := by
  have lift := @HasCIRPhysicalInteriorBranch.joint ν rate T T₀ hν hr hT ι₀ ι₁ n hs ε tol Good a ξ p
    (fun t : I => q 0 t.val) (fun t => c 0 t.val) r incl
  have hm := fun (h : Mark) (x : X) (hx : Good h x) =>
    HasCIRSignedWitnesses.pathMarginal hν hr hT n a q c hs ξ p stationary R
      hq hc hrf hp hpos incl hi r href tol h x (hg h x hx).1.1.1
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp2 (← Lean.Meta.getFVarFromUserName `lift)
      (← Lean.Meta.getFVarFromUserName `hm)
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
