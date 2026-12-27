/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPricingPathsOfCorrections
import DufetelleMath.MathematicalFinance.CIRPricingDateRegularity
import DufetelleMath.MathematicalFinance.CIRPerturbedPathFamily

/-! A common analytic neighborhood with physical path prices for all grids. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace
attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable {T : ℝ} {D : Type} [iG : NormedAddCommGroup D] [iS : NormedSpace ℝ D]
    {s : ℕ} (hT : 0 < T) (hs : 2 ≤ s)
    {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ)
    [iF : IsLocallyFiniteMeasure (cirEnergyMeasure ν rate 0 false)]

local notation "Θ" => Icc (0 : ℝ) T
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "Pair" => (Dir × Dir)
local notation "Factor" => (cirFactorDirections T : Type)
local notation "Param" => (Factor × Pair)
local notation "W" => (Θ → ℝ → ℝ)
local notation "Path" => (ℝ → ℝ → ℝ)
local notation "Space" => cirPricingFieldSpace hT.le s
local notation "Eval" => scalarPriceRepresentative hT.le hs
local notation "obs[" w "," y "]" => (fun z : Θ × ℝ => Eval (w y) z.1 z.2)
local notation "Vert[" e "]" => ((ContinuousLinearMap.fst ℝ Factor Pair).comp e)
local notation "Joint" => IsCIRPerturbedTimeForm hT.le hs hν hr ξ 0
local notation "b₀[" a "]" => (ξ * Real.sqrt (a * rate / ν))
local notation "cl" => clampTimeInterval hT.le
local notation "μ" => cirEnergyMeasure ν rate 0 false
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (V →L[ℝ] (V →L[ℝ] ℝ))

local notation "H" => (Lp ℝ 2 μ : Type)
local notation "Op" => (H →L[ℝ] H)
local notation "Uni" => HasCIRUniqueFormAdjoint (ν := ν) (rate := rate) 0
local notation "Step" => IsCIRFormStep ν rate 0
local notation "J[" a "," q "," r "," c "," w "," p "," m "," n "," e "]" =>
  cirPricingFormFamily hT hs hν hr ξ a q r c w p m n e

local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "jet[" q "]" => (fun t : Θ => q 0 t.val)

local notation "State" => (ℝ × ℝ)
local notation "Traj" => ContinuousMap (↥Θ) State
local notation "Law" => IsCIRPerturbedRealizedPath (ν := ν) (rate := rate) hT ξ
local notation "Price" => HasCIRPerturbedPathPriceAdjoint (ν := ν) (rate := rate) hT
local notation "field[" w "]" => fun y => cirPricingObservedField hT hs (w y)

private theorem add_realization {A : Type} (Good ZeroAt : A → Prop) (P R : A → A → Prop)
    (h : ∃ m n, Good m ∧ Good n ∧ ZeroAt m ∧ ZeroAt n ∧ P m n)
    (k : ∀ m n, P m n → R m n) :
    ∃ m n, Good m ∧ Good n ∧ ZeroAt m ∧ ZeroAt n ∧ P m n ∧ R m n := by
  obtain ⟨m,n,ha,hb,hm,hn,hp⟩ := h
  exact ⟨m,n,ha,hb,hm,hn,hp,k m n hp⟩

/-- Prices on a common path family for this particular pair of corrections. -/
def HasCIRCorrectionPaths (a : ℝ) (q c : B) (r : W) (Q : Path)
    (e : D →L[ℝ] Param) (w p : D → Space) (m n : D → Pair) : Prop :=
  ∃ R : D → Measure Traj, ∀ᶠ y in 𝓝 0,
    Law a Q (c 0) (cirPricingObservedField hT hs (w y)) (cirPricingObservedField hT hs (p y))
      (e y) (J[a,jet[q],r,(c 0),w,p,m,n,e] y) (R y) ∧
    Price Q (J[a,jet[q],r,(c 0),w,p,m,n,e]) R y

/-- The selected analytic correction directions realize both the pricing
forms and one family of continuous path laws with all marked prices. -/
def HasCIRPathObservation (a : ℝ) (q c : B) (r : W) (Q : Path)
    (e : D →L[ℝ] Param) (w p : D → Space) : Prop :=
  ∃ m n : D → Pair, AnalyticAt ℝ m 0 ∧ AnalyticAt ℝ n 0 ∧ m 0 = 0 ∧ n 0 = 0 ∧
    (∀ᶠ y in 𝓝 0, IsCIRJointCorrectionProfile (e y) (m y) (n y) ∧
      Uni (J[a,jet[q],r,(c 0),w,p,m,n,e]) y) ∧
    HasCIRCorrectionPaths hT hs hν hr ξ a q c r Q e w p m n

/-- All base points use the original pricing observation. The input type
is definitionally the same bundled field as in the marked adjoint. -/
def HasCIRPricingPathTransfer (a : ℝ) (q c : B) (r : W) (Q : Path)
    (e : D →L[ℝ] Param) : Prop :=
  ∀ (w p : D → Space) (_href : HasCIRPricingReference ν rate Q jet[q] jet[c] r (id : Θ → Θ))
    {l : ℕ} {C : ℝ} (_hc : ∀ τ : Measure ℝ, IsCIRBoundedPriceJet τ c (l+2) C)
    (_h : HasCIRPricingObservation hT.le hs hν hr ξ 0 a q c r e w p),
    HasCIRPathObservation hT hs hν hr ξ a q c r Q e w p

theorem cirPricingPathTransfer (a : ℝ) (q c : B) (r : W) (Q : Path) (e : D →L[ℝ] Param) :
    HasCIRPricingPathTransfer hT hs hν hr ξ a q c r Q e := by
  intro w p href l C hc h
  let A := D → Pair
  let good := fun m : D → Pair => AnalyticAt ℝ m 0
  let zeroAt := fun m : D → Pair => m 0 = 0
  let pred := fun m n : D → Pair => ∀ᶠ y in 𝓝 0,
    IsCIRJointCorrectionProfile (e y) (m y) (n y) ∧ Uni (J[a,jet[q],r,(c 0),w,p,m,n,e]) y
  let paths := HasCIRCorrectionPaths hT hs hν hr ξ a q c r Q e w p
  have realize (m n : D → Pair) : pred m n → paths m n :=
    @cirPricingPathsOfCorrections T D iG iS s hT hs ν rate hν hr ξ iF
      a q c r Q e w p m n href l C hc
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`A,`good,`zeroAt,`pred,`paths,`h,`realize].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let proof := Lean.mkAppN (Lean.mkConst ``add_realization) vars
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
