/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedAdjoint
import DufetelleMath.MathematicalFinance.CIRJointProfileOnMarket

/-! Physical covariance decomposition and analytic marked adjoints on a common neighborhood. -/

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

/-- The relative and additive covariance increments are computed analytically
from the actual perturbations. One common neighborhood suffices for all
finite schedules with bounded signed Borel marks. -/
def HasCIRPhysicalPerturbedAdjoint : Prop :=
  ∀ {T₀ a Q C N κ β ε : ℝ} {q c r : Icc (0 : ℝ) T₀ → ℝ → ℝ}, 0 < κ → 0 ≤ β →
    HasCIRFrozenBand hν hr ξ j a q c r Q C N κ β →
    IsCIRLightTolerance hν hr ξ j a Q C κ ε →
    ∀ {ι : Θ → Icc (0 : ℝ) T₀}, Measurable ι →
    IsCIRBoundedMultiplier Fix[q ∘ ι] → IsCIRBoundedMultiplier Fix[c ∘ ι] →
    IsCIRBoundedMultiplier (fun z : Ω => deriv (c (ι z.1)) z.2.1) →
    ∀ (w p : D → Space) (e : D →L[ℝ] Param),
    (∀ᶠ y in 𝓝 0, IsCIRScalarPricingInput hT w p y ε) →
    ∃ u v : D → Pair, AnalyticAt ℝ u 0 ∧ AnalyticAt ℝ v 0 ∧ u 0 = 0 ∧ v 0 = 0 ∧
      ∀ᶠ y in 𝓝 0, IsCIRJointCorrectionProfile (e y) (u y) (v y) ∧
        Uni (Joint a (ξ * Real.sqrt (a * rate / ν)) (q ∘ ι) (c ∘ ι) (r ∘ ι)
          w p u v Vertical[e]) y

include T D iG iS s hT hs ν rate hν hr ξ j iF in
theorem cirPhysicalPerturbedAdjoint :
    HasCIRPhysicalPerturbedAdjoint (D := D) hT hs hν hr ξ j := by
  intro T₀ a Q C N κ β ε q c r hκ hβ hb ht ι hι hq hc hd w p e h
  have he := @exists_cirJointProfileOnMarket T D iG iS s e
  refine he.elim fun u hu => hu.elim fun v hv =>
    ⟨u,v,hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,?_⟩
  have hA := @cirPerturbedAdjoint T D iG iS s hT hs ν rate hν hr ξ j iF
  have hB := @hA T₀ a Q C N κ β ε q c r hκ hβ hb ht ι hι hq hc hd
    (ξ * Real.sqrt (a * rate / ν)) w p u v Vertical[e] h hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
  have hc := hv.2.2.2.2.and hB
  -- Identify the resulting joint profile and adjoint. Kernel conversion checks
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
