/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProjectedPerturbedMarkets
import DufetelleMath.MathematicalFinance.CIRPerturbedGenerator
import DufetelleMath.MathematicalFinance.CIRPerturbedRateField

/-! The projected market carries the physical rates and integrates the full generator. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

open DufetelleMath.Analysis

section General

variable {ν rate T₀ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "I" => Icc (0 : ℝ) T₀
local notation "P₀" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)
local notation "B" => (ℕ → ℝ → ℝ → ℝ)

/-- On each initial interval the covariance is identified with the
prescribed correlation and the actual calibrated volatility. -/
def HasCIRGeneratorPerturbedMarkets (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ) (q c : B)
    (P : P₀) (stationary : Bool) (τ r δ : ℝ) (p : ℝ → ℝ → ℝ) (ρ : I → ℝ → ℝ) : Prop :=
  IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ ∧
  ∃ R : ℝ, 0 < R ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRPerturbedJetBranch hν hr ht n (fun h u x w y =>
      (((((IsCIRStateRadius hν hr ht n R x ∧
        IsCIRSignedPerturbedState hν hr ht n hs a ξ q c (P t) stationary R h u x w y) ∧
        @IsCIRAdmissiblePerturbation t.val ν rate ξ r δ n u) ∧ IsCIRNonnegativeState hν hr ht n x) ∧
        IsCIRProbabilityState hν hr ht n p x) ∧
          HasCIRMarkedProjection hν hr ht n hs a p h u.2.1 x w y) ∧
      HasCIRPerturbedGenerator hν hr ht n hs a ξ (c 0) p u x w y ∧
      HasCIRPerturbedRates ht ν rate a ξ n hs (c 0)
        (fun s => ρ (initialIntervalTimeInclusion t.prop.2 s)) u w y)

theorem HasCIRProjectedPerturbedMarkets.generator (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (P : P₀) (stationary : Bool) (τ r δ : ℝ) (p : ℝ → ℝ → ℝ)
    (ρ : I → ℝ → ℝ) (ha : 0 < a)
    (hc : Measurable (fun s : ℝ × ℝ => c 0 s.1 s.2) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t x, |c 0 t x| ≤ C)
    (hcρ : ∀ t : I, ∀ x, |ρ t x| ≤ r ∧ c 0 t.val x = ξ*Real.sqrt (a*rate/ν)*ρ t x)
    (sol : HasCIRProjectedPerturbedMarkets hν hr n hs a ξ q c P stationary τ r δ p) :
    HasCIRGeneratorPerturbedMarkets hν hr n hs a ξ q c P stationary τ r δ p ρ := by
  let R := sol.2.choose
  have br := sol.2.choose_spec.2
  refine ⟨sol.1,R,sol.2.choose_spec.1,?_⟩
  intro t hT hτ
  let Signed := @IsCIRSignedPerturbedState ν rate t.val hν hr hT ι₀ ι₁ n hs a ξ q c (P t) stationary R
  let Rad := @IsCIRStateRadius ν rate t.val hν hr hT ι₀ ι₁ n R
  let Pos := @IsCIRNonnegativeState ν rate t.val hν hr hT ι₀ ι₁ n
  let Prob := @IsCIRProbabilityState ν rate t.val hν hr hT ι₀ ι₁ n p
  let ρ' := fun s => ρ (initialIntervalTimeInclusion t.prop.2 s)
  let Good := fun h u x w y => ((((Rad x ∧ Signed h u x w y) ∧
    @IsCIRAdmissiblePerturbation t.val ν rate ξ r δ n u) ∧ Pos x) ∧ Prob x) ∧
    HasCIRMarkedProjection hν hr hT n hs a p h u.2.1 x w y
  let Goal := fun h u x w y => Good h u x w y ∧
    HasCIRPerturbedGenerator hν hr hT n hs a ξ (c 0) p u x w y ∧
    HasCIRPerturbedRates hT ν rate a ξ n hs (c 0) ρ' u w y
  have lift := @HasCIRPerturbedJetBranch.mono ν rate t.val hν hr hT ι₀ ι₁ n Good Goal
  have base := br t hT hτ
  have ge := hasCIRPerturbedGenerator hν hr hT n hs a ξ (c 0) p
  have ra := HasCIRMarkedProjection.rates hν hr hT n hs a ξ r δ (c 0) p ρ'
  have proj : ∀ᶠ u in 𝓝 0, ∀ h x w y, Good h u x w y → Goal h u x w y :=
    Eventually.of_forall fun u h x w y hg =>
      ⟨hg,ge u x w y hc hg.2.1,ra h u x w y ha
        (fun s => hcρ (initialIntervalTimeInclusion t.prop.2 s)) sol.1 hg.1.1.1.2 hg.2⟩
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
