/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairBandAction
import DufetelleMath.MathematicalFinance.CIRLocalScalarPriceTimeProduct
import DufetelleMath.MathematicalFinance.CIRPhysicalJointAction

/-! Reference action evaluated at the two observed scalar profiles. -/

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
local notation "U" => (Θ × ℝ)

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

variable {s : ℕ}
local notation "Dir" => (cirJointVarianceDirections T s : Type)
local notation "V" => cirJointVarianceValue

attribute [local instance] cirBandMarkGraphGroup cirBandMarkGraphSpace

variable (hT : 0 ≤ T) (hs : 2 ≤ s)
local notation "Space" => (cirUniformScalarPriceTimeSpace hT s : Type)
local notation "XG" => scalarUniformGroup hT (s := s)
local notation "XN" => scalarUniformNormedSpace hT (s := s)
local notation "Eval" => scalarPriceRepresentative hT hs

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [iF : IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "R" => (Θ → ℝ → ℝ)
local notation "Fix[" u "]" => (fun r : Ω => u r.1 r.2.1)
local notation "Val[" w "]" => (fun y t z => 1 + Eval (w y) t z)
local notation "Der[" w "]" => (fun y t => deriv (Eval (w y) t))
local notation "Jet[" w "]" => (fun y => V (w y))
local notation "Dx[" w "]" =>
  (fun y t (z : Z) => deriv (fun x => V (w y) t (x,z.2)) z.1)

local notation "μ" => cirEnergyMeasure ν rate j false
local notation "Graph" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "Y" => (Graph →L[ℝ] Graph →L[ℝ] ℝ)
local notation "N[" w "]" => cirScalarTimeJetNorm (s := s) hT w

/-- Both scalar increments use the same uniform jet bound. -/
def IsCIRScalarPricingInput (w p : D → Space) (x : D) (ε : ℝ) : Prop :=
  IsCIRScalarFieldInput hT w x ∧ IsCIRScalarFieldInput hT p x ∧
  max N[w x] N[p x] ≤ cirIncrementJetTolerance ε

def IsCIRScalarJetForm (a : ℝ) (q c r : R) (w p : D → Space) (y : D) (i : Θ) (A : Y) : Prop :=
  IsCIRBandTimeForm hν hr ξ j a (q i) (c i) (r i)
    (Eval (w y) i) (deriv (Eval (w y) i)) (Eval (p y) i) A

local notation "Form" => IsCIRScalarJetForm hT hs hν hr ξ j

def HasCIRScalarJetFormUniqueness : Prop :=
  ∀ {a : ℝ} {q c r : R} {w p : D → Space}
    {y : D} {i : Θ} {A A' : Y},
    Form a q c r w p y i A → Form a q c r w p y i A' → A = A'

include T D s hT hs ν rate hν hr ξ j iF in
omit iG iS in
theorem cirScalarJetFormUniqueness :
    HasCIRScalarJetFormUniqueness (D := D) hT hs hν hr ξ j := by
  intro a q c r w p y i A A' h h'
  exact @IsCIRBandTimeForm.unique ν rate hν hr ξ j iF a (q i) (c i) (r i)
    (Eval (w y) i) (deriv (Eval (w y) i)) (Eval (p y) i) A A' h h'

/-- The selected reference dates are allowed to lie on a longer
interval than the relative market observations. -/
def HasCIRScalarJetAction : Prop :=
  ∀ {T₀ a Q C N₀ κ β ε : ℝ} {q c r : Icc (0 : ℝ) T₀ → ℝ → ℝ},
    HasCIRFrozenBand hν hr ξ j a q c r Q C N₀ κ β →
    IsCIRLightTolerance hν hr ξ j a Q C κ ε →
    ∀ {ι : Θ → Icc (0 : ℝ) T₀}, Measurable ι →
    ∀ (w p : D → Space) {x : D}, IsCIRScalarPricingInput hT w p x ε →
      HasCIRBandAction (ν := ν) (rate := rate) j
        (Form a (q ∘ ι) (c ∘ ι) (r ∘ ι) w p) x (κ/2) (2*β)

include T D iG iS s hT hs ν rate hν hr ξ j iF in
theorem cirScalarJetAction :
    HasCIRScalarJetAction (D := D) hT hs hν hr ξ j := by
  intro T₀ a Q C N₀ κ β ε q c r h ht ι hι w p x hg
  have lift := @hasCIRBandAction_of_pair ν rate T₀ hν hr ξ j iF
    D Θ iG iS _ Space XG XN a Q C N₀ κ β ε q c r h ht ι hι
  let f := fun (z : Space) (v : U) => Eval z v.1 v.2
  let d := fun (z : Space) (v : U) => deriv (Eval z v.1) v.2
  have hf := fun (θ : ℝ → Θ) (hθ : Measurable θ) => cirScalarFrozenData hT hs μ hθ
  have hw := hg.1
  have hp := hg.2.1
  have he := hg.2.2
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`f,`d,`hf,`w,`p,`x,`hw,`hp,`he].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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

end DufetelleMath.MathematicalFinance
