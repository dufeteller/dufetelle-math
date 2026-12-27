/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCalibratedJetTransfer
import DufetelleMath.MathematicalFinance.CIRPathForwardMarkets

/-! The forward state coincides with every marginal of the continuous pricing law. -/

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

/-- The calibrated state, every evaluation marginal and all prices on the continuous
realization are obtained on the same initial intervals, with a common state radius. -/
def HasCIRCalibratedForwardMarkets (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ) (q c : B)
    (P : P₀) (stationary : Bool) (τ r δ : ℝ) (p : ℝ → ℝ → ℝ) (ρ b : I → ℝ → ℝ) : Prop :=
  IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ ∧
  ∃ R : ℝ, 0 < R ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRCalibratedJetBranch hν hr ht n hs a ξ q c
      (b ∘ initialIntervalTimeInclusion t.prop.2) p (fun h u x w y =>
      (((((((IsCIRStateRadius hν hr ht n R x ∧
        IsCIRSignedPerturbedState hν hr ht n hs a ξ q c (P t) stationary R h u x w y) ∧
        @IsCIRAdmissiblePerturbation t.val ν rate ξ r δ n u) ∧ IsCIRNonnegativeState hν hr ht n x) ∧
        IsCIRProbabilityState hν hr ht n p x) ∧
          HasCIRMarkedProjection hν hr ht n hs a p h u.2.1 x w y) ∧
      HasCIRPerturbedGenerator hν hr ht n hs a ξ (c 0) p u x w y ∧
      HasCIRPerturbedRates ht ν rate a ξ n hs (c 0)
        (fun s => ρ (initialIntervalTimeInclusion t.prop.2 s)) u w y) ∧
      IsCIRPerturbedStateForward hν hr ht n a c hs ξ p u x w y) ∧
      IsCIRPerturbedStateMarginal hν hr ht n a p h x)

theorem HasCIRPathForwardMarkets.calibrated (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (P : P₀) (stationary : Bool) (τ r δ : ℝ) (p : ℝ → ℝ → ℝ)
    (ρ b : I → ℝ → ℝ)
    (href : ∀ t : I, 0 < t.val → HasCIRPricingReference ν rate p
      (fun z : I => q 0 z.val) (fun z => c 0 z.val) b (initialIntervalTimeInclusion t.prop.2))

    (hpos : ∀ t ∈ Ioo 0 T₀, ∀ z, 0 < p t z)
    (hmov : ∀ t : I, 0 < t.val →
      HasCIRMovingLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c stationary p (P t 0))
    (hp : ∀ t : I, IsCIRRegularReference ν rate t.val p)
    {Q C₀ : ℝ} (hq : ∀ σ : Measure ℝ, IsCIRBoundedPriceJet σ q (n+1) Q)
    (hc : ∀ σ : Measure ℝ, IsCIRBoundedPriceJet σ c (n+2) C₀)
    (sol : HasCIRPathForwardMarkets hν hr n hs a ξ q c P stationary τ r δ p ρ b) :
    HasCIRCalibratedForwardMarkets hν hr n hs a ξ q c P stationary τ r δ p ρ b := by
  let R := sol.2.choose
  have br := sol.2.choose_spec.2
  refine ⟨sol.1,R,sol.2.choose_spec.1,?_⟩
  intro t hT hτ
  let Signed := @IsCIRSignedPerturbedState ν rate t.val hν hr hT ι₀ ι₁ n hs a ξ q c (P t) stationary R
  let Rad := @IsCIRStateRadius ν rate t.val hν hr hT ι₀ ι₁ n R
  let Pos := @IsCIRNonnegativeState ν rate t.val hν hr hT ι₀ ι₁ n
  let Prob := @IsCIRProbabilityState ν rate t.val hν hr hT ι₀ ι₁ n p
  let ρ' := fun s => ρ (initialIntervalTimeInclusion t.prop.2 s)
  let Proj := fun h u x w y => ((((Rad x ∧ Signed h u x w y) ∧
    @IsCIRAdmissiblePerturbation t.val ν rate ξ r δ n u) ∧ Pos x) ∧ Prob x) ∧
    HasCIRMarkedProjection hν hr hT n hs a p h u.2.1 x w y
  let Good := fun h u x w y => Proj h u x w y ∧
    HasCIRPerturbedGenerator hν hr hT n hs a ξ (c 0) p u x w y ∧
    HasCIRPerturbedRates hT ν rate a ξ n hs (c 0) ρ' u w y
  let Joint := fun h u x w y => Good h u x w y ∧
    IsCIRPerturbedStateForward hν hr hT n a c hs ξ p u x w y
  let Goal := fun h u x w y => Joint h u x w y ∧ IsCIRPerturbedStateMarginal hν hr hT n a p h x

  have wit := IsCIRSignedPerturbedState.totalTrace hν hr hT n hs a ξ q c (P t) stationary R p
    (hq (volume.restrict (Ioc 0 t.val))) (hc (volume.restrict (Ioc 0 t.val))) (hmov t hT) (hp t)
  have imp : ∀ h u x w y, Goal h u x w y → IsCIRJetTotalTrace hν hr hT n hs a ξ c p u x w y := by
    intro h u x w y hg
    have pos := hg.1.1.1.1.1
    exact wit h u x w y pos.1.1.2 pos.2
  have br₀ := br t hT hτ
  have ref := (href t hT).reindex
  have hpos' : ∀ z ∈ Ioo 0 t.val, ∀ x, 0 < p z x :=
    fun z hz => hpos z ⟨hz.1,hz.2.trans_le t.prop.2⟩
  have lift := cirCalibratedJetTransfer hν hr hT n hs a ξ q c (b ∘ initialIntervalTimeInclusion t.prop.2) p
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`Goal,`ref,`hpos',`n,`C₀,`hc,`imp,`br₀].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
