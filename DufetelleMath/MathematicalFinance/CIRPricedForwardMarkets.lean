/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMarginalPerturbedMarkets
import DufetelleMath.MathematicalFinance.CIRPricedPerturbedMarkets
import DufetelleMath.MathematicalFinance.CIRPricedJetMono

/-! Physical laws of the state whose scalar pair is used by the marked adjoint. -/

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

/-- The actual marginal on every initial interval solves the scalar market equation.
The state and the perturbations in the joint equation are retained. -/
def HasCIRPricedForwardMarkets (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ) (q c : B)
    (P : P₀) (stationary : Bool) (τ r δ : ℝ) (p : ℝ → ℝ → ℝ) (ρ b : I → ℝ → ℝ) : Prop :=
  IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ ∧
  ∃ R : ℝ, 0 < R ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRPricedPerturbedJetBranch hν hr ht n hs a ξ q c
      (b ∘ initialIntervalTimeInclusion t.prop.2) (fun h u x w y =>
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

/-- All the displayed equations and the marked propagators share one
realization. No second choice of either scalar increment is needed. -/
theorem HasCIRPricedPerturbedMarkets.forward (n : ℕ) (hs : 2 ≤ n+1) (a ξ : ℝ)
    (q c : B) (P : P₀) (stationary : Bool) (τ r δ : ℝ) (p : ℝ → ℝ → ℝ)
    (ρ b : I → ℝ → ℝ) {Q C : ℝ} (ha : 0 < a)
    (hjets : ∀ t : I, IsCIRBoundedPriceJet (volume.restrict (Ioc 0 t.val)) q (n+1) Q ∧
      IsCIRBoundedPriceJet (volume.restrict (Ioc 0 t.val)) c (n+2) C)
    (href : ∀ t : I, 0 < t.val →
      HasCIRMovingLightReference hν hr ξ ((0 : ℤ) : ℝ) a q c stationary p (P t 0))
    (hp : ∀ t : I, IsCIRRegularReference ν rate t.val p)
    (hprob : ∀ t : I, IsCIRProbabilityReference ν rate (p t.val))
    (hbal : ∀ (t : I) (ht : 0 < t.val), HasCIRMassBalance (ν := ν) (rate := rate) ht
      ((0 : ℤ) : ℝ) p (P t 0))
    (hc : Measurable (fun s : ℝ × ℝ => c 0 s.1 s.2) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ t x, |c 0 t x| ≤ M)
    (hcρ : ∀ t : I, ∀ x, |ρ t x| ≤ r ∧ c 0 t.val x = ξ*Real.sqrt (a*rate/ν)*ρ t x)
    (sol : HasCIRPricedPerturbedMarkets hν hr n hs a ξ q c P stationary τ r δ b) :
    HasCIRPricedForwardMarkets hν hr n hs a ξ q c P stationary τ r δ p ρ b := by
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
  let PosState := fun h u x w y => ((Rad x ∧ Signed h u x w y) ∧
    @IsCIRAdmissiblePerturbation t.val ν rate ξ r δ n u) ∧ Pos x
  have lift := @HasCIRPricedPerturbedJetBranch.mono ν rate t.val hν hr hT ι₀ ι₁ n hs a ξ q c
    (b ∘ initialIntervalTimeInclusion t.prop.2)
  have base := br t hT hτ
  have project := IsCIRSignedPerturbedState.projection hν hr hT n hs a ξ q c (P t) stationary R p
  have ge := hasCIRPerturbedGenerator hν hr hT n hs a ξ (c 0) p
  have ra := HasCIRMarkedProjection.rates hν hr hT n hs a ξ r δ (c 0) p ρ'
  have fw := IsCIRSignedPerturbedState.forward hν hr hT n hs a ξ q c (P t) stationary R p
    (hjets t).1 (hjets t).2 (href t hT) (hp t)
  have marginal := IsCIRPerturbedStateForward.marginal hν hr hT n hs a ξ c p
  have imp : ∀ᶠ u in 𝓝 0, ∀ h x w y, PosState h u x w y → Goal h u x w y := by
    refine Eventually.of_forall fun u h x w y hg => ?_
    have hsign := hg.1.1.2
    have hm := IsCIRSignedPerturbedState.probability hν hr hT n (hs := hs) (a₀ := a) (ξ := ξ)
      (q := q) (c := c) (stationary := stationary) (tol := R) (h := h) (u := u)
      (x := x) (w := w) (y := y) p (P t)
      (fun z => hprob ⟨z.val,z.property.1,z.property.2.trans t.property.2⟩) (hbal t hT) hsign hg.2
    have he := project h u x w y (hp t) hsign hg.2 hm
    have hgen := ge u x w y hc he.1
    have hrates := ra h u x w y ha
      (fun s => hcρ (initialIntervalTimeInclusion t.prop.2 s)) sol.1 hg.1.2 he
    have hfw := fw h u x w y hsign hg.2
    exact ⟨⟨⟨⟨⟨hg,hm⟩,he⟩,hgen,hrates⟩,hfw⟩,marginal h u x w y hfw hgen he⟩
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`PosState,`Goal,`base,`imp].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
