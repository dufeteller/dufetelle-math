/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalPerturbedAdjoint
import Foundations.Analysis.TimeContinuousImageGraphInitialInterval
import DufetelleMath.MathematicalFinance.CIRReferencePriceBounds

/-! Marked adjoints for a restricted reference and its two observed market functions. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {T : ℝ} {D : Type} [iG : NormedAddCommGroup D] [iS : NormedSpace ℝ D]
local notation "Θ" => Icc (0 : ℝ) T
local notation "Z" => (ℝ × ℝ)
local notation "Ω" => (Θ × Z)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {s : ℕ}
local notation "Dir" => (cirJointVarianceDirections T s : Type)

variable (hT : 0 ≤ T) (hs : 2 ≤ s)
local notation "Space" => (cirUniformScalarPriceTimeSpace hT s : Type)

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [iF : IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "Fix[" u "]" => (fun r : Ω => u r.1 r.2.1)
local notation "Pair" => (Dir × Dir)
local notation "Factor" => (cirFactorDirections T : Type)
local notation "Param" => (Factor × Pair)
local notation "Uni" => HasCIRUniqueFormAdjoint (ν := ν) (rate := rate) j
local notation "Joint" => IsCIRPerturbedTimeForm hT hs hν hr ξ j
local notation "Vertical[" e "]" => ((ContinuousLinearMap.fst ℝ Factor Pair).comp e)

local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "R" => (Θ → ℝ → ℝ)
local notation "Jet[" q "]" => (fun i : Θ => q 0 i.val)

/-- The fields in the price propagators are read from the same
two functions for every grid and all sufficiently small parameters. -/
def HasCIRPricingObservation (a : ℝ) (q c : B) (r : R) (e : D →L[ℝ] Param)
    (w p : D → Space) : Prop :=
  ∃ u v : D → Pair, AnalyticAt ℝ u 0 ∧ AnalyticAt ℝ v 0 ∧ u 0 = 0 ∧ v 0 = 0 ∧
    ∀ᶠ y in 𝓝 0, IsCIRJointCorrectionProfile (e y) (u y) (v y) ∧
      Uni (Joint a (ξ * Real.sqrt (a * rate / ν)) Jet[q] Jet[c] r w p u v Vertical[e]) y

local notation "Obs" => HasCIRPricingObservation hT hs hν hr ξ j
local notation "At[" T₀ "," q "]" => (fun i : Icc (0 : ℝ) T₀ => q 0 i.val)
local notation "Incl[" h "]" => (initialIntervalTimeInclusion h)

/-- The same frozen reference works on every initial interval. -/
def HasCIRPricingTransfer : Prop :=
  ∀ {T₀ a Q C N κ β ε : ℝ} {q c : B} {r : Icc (0 : ℝ) T₀ → ℝ → ℝ} (hi : T ≤ T₀),
    0 < κ → 0 ≤ β →
    HasCIRFrozenBand hν hr ξ j a At[T₀,q] At[T₀,c] r Q C N κ β →
    IsCIRLightTolerance hν hr ξ j a Q C κ ε → HasCIRReferencePriceBounds T q c →
    ∀ (e : D →L[ℝ] Param) (w p : D → Space),
    (∀ᶠ y in 𝓝 0, IsCIRScalarPricingInput hT w p y ε) →
      Obs a q c (r ∘ Incl[hi]) e w p

include T D iG iS s hT hs ν rate hν hr ξ j iF in
theorem cirPricingTransfer :
    HasCIRPricingTransfer (D := D) hT hs hν hr ξ j := by
  intro T₀ a Q C N κ β ε q c r hi hκ hβ hb ht hm e w p h
  have lift := @cirPhysicalPerturbedAdjoint T D iG iS s hT hs ν rate hν hr ξ j iF
  have hι := (initialIntervalTimeInclusion hi).measurable
  have hc := @lift T₀ a Q C N κ β ε At[T₀,q] At[T₀,c] r hκ hβ hb ht
    Incl[hi] hι hm.1 hm.2.1 hm.2.2 w p e h
  -- Identify the restriction with its time evaluation. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof ← Lean.Meta.getFVarFromUserName `hc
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
