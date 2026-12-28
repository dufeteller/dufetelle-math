/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCalibratedDiffusions
import DufetelleMath.MathematicalFinance.CIRPhysicalResetBranch

/-! A common calibration radius for signed products and threshold reset puts. -/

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

local notation "score" => (fun t : I => q 0 t.val)
local notation "cov" => (fun t : I => c 0 t.val)

theorem HasCIRLinkedState.reset (hs : 2 ≤ n+1) (Q C : ℝ) (R : Eqn) (H : ℝ)
    (stationary : Bool) (r d ε : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (b : I → ℝ → ℝ)
    (incl : Θ → I) {M N L k β η : ℝ}
    (hi : Measurable incl) (hk : 0 < k) (hβ : 0 ≤ β)
    (href : HasCIRFrozenBand hν hr ξ j₀ a score cov b M N L k β)
    (htol : IsCIRLightTolerance hν hr ξ j₀ a M N k η)
    (hp : IsCIRRegularReference ν rate T p)
    (h : HasCIRLinkedState hν hr hT n a q c hs Q C R H stationary r d ε
      (cirIncrementJetTolerance η) p ξ (fun Good =>
        HasCIRPhysicalFrozenBranch hν hr hT n hs ε (cirIncrementJetTolerance η)
          Good a ξ p score cov b incl)) :
    HasCIRLinkedState hν hr hT n a q c hs Q C R H stationary r d ε
      (cirIncrementJetTolerance η) p ξ (fun Good =>
        HasCIRPhysicalResetBranch hν hr hT n hs ε (cirIncrementJetTolerance η)
          Good a ξ p score cov b incl) := by
  refine HasCIRLinkedState.transfer hν hr hT n a q c hs Q C R H stationary r d ε
    (cirIncrementJetTolerance η) p ξ ?_ h
  intro Good _ hgood
  exact HasCIRPhysicalFrozenBranch.reset hν hr hT n hs ε Good a ξ p score cov b incl
    hi hk hβ href htol hp hgood

local notation "P₀" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)

/-- At every initial horizon the local contraction and the weak solution with
signed products and reset puts use one analytic state on the same closed market ball. -/
def HasCIRCalibratedReset (hs : 2 ≤ n+1) (P : P₀) (stationary : Bool)
    (τ tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (b : I → ℝ → ℝ) : Prop :=
  ∃ Q C H r d ε : ℝ, 0 < r ∧ 0 < d ∧ 0 < ε ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRLinkedState hν hr ht n a q c hs Q C (P t) H stationary r d ε tol p ξ
      (fun Good => HasCIRPhysicalResetBranch hν hr ht n hs ε tol Good a ξ p
        (fun s : I => q 0 s.val) (fun s : I => c 0 s.val) b (initialIntervalTimeInclusion t.prop.2))

theorem HasCIRCalibratedDiffusions.reset (hs : 2 ≤ n+1) (P : P₀) (stationary : Bool)
    (τ : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (b : I → ℝ → ℝ)
    {M N L k β η : ℝ} (hk : 0 < k) (hβ : 0 ≤ β)
    (href : HasCIRFrozenBand hν hr ξ j₀ a (fun t : I => q 0 t.val) (fun t => c 0 t.val) b M N L k β)
    (htol : IsCIRLightTolerance hν hr ξ j₀ a M N k η)
    (hp : ∀ t : I, IsCIRRegularReference ν rate t.val p)
    (h : HasCIRCalibratedDiffusions hν hr n a q c hs P stationary τ (cirIncrementJetTolerance η) p ξ b) :
    HasCIRCalibratedReset hν hr n a q c hs P stationary τ (cirIncrementJetTolerance η) p ξ b := by
  refine h.elim fun Q h₁ => h₁.elim fun C h₂ => h₂.elim fun H h₃ => h₃.elim fun r h₄ =>
    h₄.elim fun d h₅ => h₅.elim fun ε he => ⟨Q,C,H,r,d,ε,he.1,he.2.1,he.2.2.1,?_⟩
  intro t ht hτ
  let incl := initialIntervalTimeInclusion t.prop.2
  have move := HasCIRLinkedState.reset hν hr ht n a q c hs Q C (P t) H stationary r d ε p ξ b incl
    incl.continuous.measurable hk hβ href htol (hp t)
  have witness := he.2.2.2 t ht hτ
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp (← Lean.Meta.getFVarFromUserName `move)
      (← Lean.Meta.getFVarFromUserName `witness)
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
