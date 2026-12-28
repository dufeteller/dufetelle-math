/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPositivePerturbedMarkets
import DufetelleMath.MathematicalFinance.CIRSignedPricingBound
import DufetelleMath.MathematicalFinance.CIRPricedJetTransfer

/-! Synchronized positive states and marked price propagators on all initial intervals. -/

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

/-- The marked propagator uses the scalar observations of the positive physical state.
The state radius is common to the initial intervals. -/
def HasCIRPricedPerturbedMarkets (n : ℕ) (hs : 2 ≤ n+1) (a₀ ξ : ℝ) (q c : B)
    (P : P₀) (stationary : Bool) (τ r δ : ℝ) (b : I → ℝ → ℝ) : Prop :=
  IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ ∧
  ∃ R : ℝ, 0 < R ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRPricedPerturbedJetBranch hν hr ht n hs a₀ ξ q c
      (b ∘ initialIntervalTimeInclusion t.prop.2) (fun h u x w y =>
      ((IsCIRStateRadius hν hr ht n R x ∧
        IsCIRSignedPerturbedState hν hr ht n hs a₀ ξ q c (P t) stationary R h u x w y) ∧
        @IsCIRAdmissiblePerturbation t.val ν rate ξ r δ n u) ∧ IsCIRNonnegativeState hν hr ht n x)

theorem HasCIRInitialPerturbedMarketsLE.priced (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (P : P₀) (stationary : Bool) (τ r δ : ℝ) {Q C κ β ε : ℝ}
    (hjets : ∀ t : I, IsCIRBoundedPriceJet (volume.restrict (Ioc 0 t.val)) q (n+1) Q ∧
      IsCIRBoundedPriceJet (volume.restrict (Ioc 0 t.val)) c (n+2) C)
    (hκ : 0 < κ) (hβ : 0 ≤ β)
    (hrf : ∀ t : I, HasCIRLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c κ β stationary (P t 0))
    (he : 0 < ε) (htol : IsCIRLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a Q C κ ε)
    (b : I → ℝ → ℝ) {U W N k m η : ℝ} (hk : 0 < k) (hm : 0 ≤ m)
    (hf : HasCIRFrozenBand hν hr ξ ((0 : ℤ) : ℝ) a (fun t : I => q 0 t.val)
      (fun t => c 0 t.val) b U W N k m)
    (htp : IsCIRLightTolerance hν hr ξ ((0 : ℤ) : ℝ) a U W k η)
    (hprice : ∀ t : I, HasCIRReferencePriceBounds t.val q c)
    (sol : HasCIRInitialPerturbedMarketsLE hν hr n hs a ξ q c P stationary τ r δ
      (min (cirPerturbedSignRadius ε) (cirIncrementJetTolerance η))) :
    HasCIRPricedPerturbedMarkets hν hr n hs a ξ q c P stationary τ r δ b := by
  let R := sol.2.choose
  have hδ := sol.1
  have hR := sol.2.choose_spec.1
  have hsize := sol.2.choose_spec.2.1
  have br := sol.2.choose_spec.2.2
  obtain ⟨d,hd,ht⟩ := exists_cirExtraTolerance hν hr (cirLightProfileBudget_nonneg a Q C) hκ
  refine ⟨hδ,R,hR,?_⟩
  intro t hT hτ
  have hj := hjets t
  have hsmall := eventually_cirTotalSourceCorrection_small hν hr hT n a q c hs
    (ξ * Real.sqrt (a * rate / ν)) ξ hj.1 hj.2 hd
  let Signed := @IsCIRSignedPerturbedState ν rate t.val hν hr hT ι₀ ι₁ n hs a ξ q c (P t) stationary R
  let Rad := @IsCIRStateRadius ν rate t.val hν hr hT ι₀ ι₁ n R
  let Good := fun h u x w y => (Rad x ∧ Signed h u x w y) ∧
    @IsCIRAdmissiblePerturbation t.val ν rate ξ r δ n u
  let Pos := @IsCIRNonnegativeState ν rate t.val hν hr hT ι₀ ι₁ n
  let Goal := fun h u x w y => Good h u x w y ∧ Pos x
  have lift := @HasCIRPerturbedJetBranch.mono ν rate t.val hν hr hT ι₀ ι₁ n Good Goal
  have base := br t hT hτ
  have sign := IsCIRSignedPerturbedState.nonneg hν hr hT n a q c hs ξ stationary (P t)
    hj.1 hj.2 hκ hβ (hrf t) he htol ht (hsize.trans (min_le_left _ _))
  have imp : ∀ᶠ u in 𝓝 0, ∀ h x w y, Good h u x w y → Goal h u x w y :=
    hsmall.mono fun u hu h x w y hx => ⟨hx,sign h u x w y hu hx.1.2⟩
  have trans := @cirPricedJetTransfer ν rate t.val hν hr hT ι₀ ι₁ n hs
  have hi := t.prop.2
  have hpr := hprice t
  have hb := @IsCIRSignedPerturbedState.pricingBound ν rate t.val hν hr hT ι₀ ι₁ n hs a ξ q c
    (P t) stationary R η (hsize.trans (min_le_right _ _))
  have small : ∀ h u x w y, Goal h u x w y → IsCIRIncrementBound hT n w y (cirIncrementJetTolerance η) :=
    fun h u x w y hg => hb h u x w y hg.1.1.2
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`base,`imp].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let pos := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) vars
    let inputs ← #[`T₀,`a,`ξ,`U,`W,`N,`k,`m,`η,`q,`c,`b,`hi,`hk,`hm,`hf,`htp,`hpr,`Goal].mapM
      (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let action := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `trans) inputs
    let proof := Lean.mkApp2 action pos
      (← Lean.Meta.getFVarFromUserName `small)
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
