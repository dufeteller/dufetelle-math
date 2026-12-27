/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinkedSolution
import DufetelleMath.MathematicalFinance.CIRInitialLinkedIncrements

/-! Common radii for the locally unique solution, calibrated diffusion and marked prices. -/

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

local notation "P₀" => (∀ t : I, ∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) t.val)

/-- At every initial horizon the local contraction and the weak solution with
signed marked prices use one analytic state on the same closed market ball. -/
def HasCIRCalibratedDiffusions (hs : 2 ≤ n+1) (P : P₀) (stationary : Bool)
    (τ tol : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (b : I → ℝ → ℝ) : Prop :=
  ∃ Q C H r d ε : ℝ, 0 < r ∧ 0 < d ∧ 0 < ε ∧ ∀ (t : I) (ht : 0 < t.val), t.val ≤ τ →
    HasCIRLinkedState hν hr ht n a q c hs Q C (P t) H stationary r d ε tol p ξ
      (fun Good => HasCIRPhysicalFrozenBranch hν hr ht n hs ε tol Good a ξ p
        (fun s : I => q 0 s.val) (fun s : I => c 0 s.val) b (initialIntervalTimeInclusion t.prop.2))

theorem HasCIRInitialLinkedIncrements.diffusions (hs : 2 ≤ n+1) (P : P₀) (stationary : Bool)
    (τ : ℝ) (p : ℝ → ℝ → ℝ) (ξ : ℝ) (b : I → ℝ → ℝ)
    {U V M N L k β η : ℝ} (hk : 0 < k) (hβ : 0 ≤ β)
    (href : HasCIRFrozenBand hν hr ξ j₀ a (fun t : I => q 0 t.val) (fun t => c 0 t.val) b M N L k β)
    (htol : IsCIRLightTolerance hν hr ξ j₀ a M N k η)
    (hjets : ∀ t : I, IsCIRBoundedPriceJet (volume.restrict (Ioc 0 t.val)) q (n+1) U ∧
      IsCIRBoundedPriceJet (volume.restrict (Ioc 0 t.val)) c (n+2) V)
    (hm : ∀ t : I, 0 < t.val → HasCIRMovingLightReference hν hr ξ j₀ a q c stationary p (P t 0))
    (hp : ∀ t : I, IsCIRRegularReference ν rate t.val p)
    (hpos : ∀ t z, 0 < p t z)
    (hprice : ∀ t : I, 0 < t.val → HasCIRPricingReference ν rate p
      (fun z : I => q 0 z.val) (fun z : I => c 0 z.val) b (initialIntervalTimeInclusion t.prop.2))
    (hcb : Measurable (fun z : ℝ × ℝ => c 0 z.1 z.2) ∧
      ∃ U : ℝ, 0 ≤ U ∧ ∀ t x, |c 0 t x| ≤ U)
    (ha : 0 < a) (hξ : 0 < ξ)
    (hρ : ∀ t : I, ∀ ht : 0 < t.val, ∃ ρ,
      IsCIRReferenceCorrelation ht ν rate ξ a (fun s : I => c 0 s.val)
        (initialIntervalTimeInclusion t.prop.2) ρ)
    (h : HasCIRInitialLinkedIncrements hν hr n hs a q c P stationary τ (cirIncrementJetTolerance η) p ξ) :
    HasCIRCalibratedDiffusions hν hr n a q c hs P stationary τ (cirIncrementJetTolerance η) p ξ b := by
  refine h.elim fun Q h₁ => h₁.elim fun C h₂ => h₂.elim fun H h₃ => h₃.elim fun r h₄ =>
    h₄.elim fun d h₅ => h₅.elim fun ε he => ⟨Q,C,H,r,d,ε,he.1,he.2.1,he.2.2.1,?_⟩
  intro t ht hτ
  let incl := initialIntervalTimeInclusion t.prop.2
  have hc : IsCIRBoundedSlice (fun z : Icc (0:ℝ) t.val × ℝ => c 0 z.1.val z.2) :=
    ⟨hcb.1.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd),
      hcb.2.choose,fun s x => hcb.2.choose_spec.2 _ x⟩
  have move := HasCIRLinkedState.frozen hν hr ht n a q c hs Q C (P t) H stationary r d ε p ξ b incl
    incl.continuous.measurable hk hβ href htol (hjets t).1 (hjets t).2 (hm t ht) (hp t)
    (fun s _ => hpos s) (fun _ => rfl) (hprice t ht) hc ha hξ (hρ t ht)
  have hs₀ := he.2.2.2 t ht hτ
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let proof := Lean.mkApp (← Lean.Meta.getFVarFromUserName `move)
      (← Lean.Meta.getFVarFromUserName `hs₀)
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
