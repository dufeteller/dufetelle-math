/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPositivePerturbedMarkets
import DufetelleMath.MathematicalFinance.CIRPerturbedMass

/-! The same perturbed branches preserve the initial gamma law and have unit mass. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

section General

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀
local notation "P₀" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)

/-- Probability at each date, with the original joint realization and sign. -/
def HasCIRProbabilityPerturbedMarkets (n : ℕ) (hs : 2 ≤ n+1) (a₀ ξ : ℝ) (q c : B)
    (P : P₀) (stationary : Bool) (τ r δ : ℝ) (p : ℝ → ℝ → ℝ) : Prop :=
  IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ ∧
  ∃ R : ℝ, 0 < R ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRPerturbedJetBranch hν hr ht n (fun h u x w y =>
      (((IsCIRStateRadius hν hr ht n R x ∧
        IsCIRSignedPerturbedState hν hr ht n hs a₀ ξ q c (P t) stationary R h u x w y) ∧
        @IsCIRAdmissiblePerturbation t.val ν rate ξ r δ n u) ∧ IsCIRNonnegativeState hν hr ht n x) ∧
        IsCIRProbabilityState hν hr ht n p x)

theorem HasCIRPositivePerturbedMarkets.probability (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (P : P₀) (stationary : Bool) (τ r δ : ℝ) (p : ℝ → ℝ → ℝ)
    (hp : ∀ t : I, IsCIRProbabilityReference ν rate (p t.val))
    (hbal : ∀ (t : I) (ht : 0 < t.val), HasCIRMassBalance (ν := ν) (rate := rate) ht
      ((0 : ℤ) : ℝ) p (P t 0))
    (sol : HasCIRPositivePerturbedMarkets hν hr n hs a ξ q c P stationary τ r δ) :
    HasCIRProbabilityPerturbedMarkets hν hr n hs a ξ q c P stationary τ r δ p := by
  let R := sol.2.choose
  have br := sol.2.choose_spec.2
  refine ⟨sol.1,R,sol.2.choose_spec.1,?_⟩
  intro t hT hτ
  let Signed := @IsCIRSignedPerturbedState ν rate t.val hν hr hT ι₀ ι₁ n hs a ξ q c (P t) stationary R
  let Rad := @IsCIRStateRadius ν rate t.val hν hr hT ι₀ ι₁ n R
  let Pos := @IsCIRNonnegativeState ν rate t.val hν hr hT ι₀ ι₁ n
  let Good := fun h u x w y => ((Rad x ∧ Signed h u x w y) ∧
    @IsCIRAdmissiblePerturbation t.val ν rate ξ r δ n u) ∧ Pos x
  have lift := HasCIRPerturbedJetBranch.probability hν hr hT n p (P t)
    (fun u => hp ⟨u.val,u.property.1,u.property.2.trans t.property.2⟩) (hbal t hT)
    (hs := hs) (a₀ := a) (ξ := ξ) (q := q) (c := c) (stationary := stationary) (tol := R)
    (Good := Good)
  have base := br t hT hτ
  have proj : ∀ h u x w y, Good h u x w y → Signed h u x w y ∧ Pos x :=
    fun _ _ _ _ _ hg => ⟨hg.1.1.2,hg.2⟩
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`base,`proj].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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

end General

end DufetelleMath.MathematicalFinance
