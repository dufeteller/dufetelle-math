/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingScalarFlow
import DufetelleMath.MathematicalFinance.CIRMovingStateForward

/-! Read the central pricing flow on the paired physical jet. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirMovingPrincipalFormGraphGroup cirMovingPrincipalFormGraphSpace
variable {ν rate T a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  (n : ℕ) (j : ℤ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "π₀" => clampTimeInterval hT.le
local notation "μe" => cirEnergyMeasure ν rate (j:ℝ) false
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "Z" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "X" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "J" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "W[" z "," i "," t "]" => cirScalarBochnerJet hT.le (n+1) z j i t
local notation "F[" z "," t "]" => cirFluxJetCoord hν hr false (n+1) (z).val.1 0 j t
local notation "G[" x "]" => cirEnergyJetCoord hν hr hT.le false (n+1) 0 j (x).val.1
local notation "U[" x "," t "]" => (G[x]).val.2 t
local notation "Rep[" hs "," z "," t "]" => scalarPriceRepresentative hT.le hs z (π₀ t)
local notation "ProdSrc" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n

variable (s : Icc (0:ℝ) T → CIRMovingSurfaceAt a₀ a₁ r)
  (d : Icc (0:ℝ) T → CIRMovingDriftAt B) (hT' : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  (hs : 2 ≤ n+1)
local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i:ℝ) T)
local notation "Sol" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "F₀[" f "]" => cirFluxJetCoord hν hr false (n+1) (f).val.1 0 j
local notation "q[" β "]" => (fun x => β * cirPriceBandScore 0 x)
local notation "In[" β "]" => IsCIRMovingResolvedInput hν hr j s d hT hT' hs q[β]
local notation "Pos" => IsCIRMovingGraphPositive (a₀:=a₀) (a₁:=a₁) (r:=r)
  (B:=B) (ξ:=ξ) hν hr j hT.le
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ

local notation "Fw[" β "]" => IsCIRMovingScalarFlow hν hr j s d hT hT' hs β

def HasCIRMovingPhysicalFlow (β ε : ℝ) (E : Eqn) : Prop :=
  ∀ (w y : Z) (x : X) (f : J), IsCIRIncrementBound hT n w y (cirIncrementJetTolerance ε) →
    Sol E f x → In[β] w y (G[x]) F₀[f] → Pos (G[x]) → Fw[β] ε w y (G[x])

theorem cirMovingState_flow {β ε : ℝ} (hb : 1 < β) (hj : (j:ℝ) = 0)
    (ha : ∀ t, ContDiff ℝ 1 (s t).a)
    (hd : ∀ t x, (d t).D x = (deriv (s t).a x + (s t).a x * q[β] x + (s t).a x) / 2)
    (hl : ∀ t x, (d t).score x = cirMovingMarketScore β j x)
    (hc : HasCIRMovingCovariance s d ν rate ξ)
    (hξ : 0 < ξ) (ht : IsCIRMovingTolerance hν hr a₀ a₁ r B ξ ε)
    (hsd : HasCIRMovingPricePath s d)
    (E : Eqn) (h : IsCIRMovingJetEquation hν hr j s d hT.le hT' (E j)) :
    HasCIRMovingPhysicalFlow hν hr hT n j s d hT' hs β ε E := by
  intro w y x f hsmall hsol hf hp
  have hn := cirMovingScalar_flow (ε:=ε) hν hr j s d hT hT' hs hb hj ha hd hl hc hξ ht hsd h
  have ht₀ := hT.le
  let u := G[x]
  let F' := F₀[f]
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let base ← #[`ν,`rate,`T,`hν,`hr].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let more ← #[`ι₀,`ι₁,`n,`E,`f,`x,`hsol,`j].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
    let he := Lean.mkAppN (Lean.mkConst ``IsCIRPhysicalStateSolution.light)
      (base.push (← Lean.Meta.getFVarFromUserName `ht₀) ++ more)
    let args := #[(← Lean.Meta.getFVarFromUserName `w),
      (← Lean.Meta.getFVarFromUserName `y),
      (← Lean.Meta.getFVarFromUserName `u),
      (← Lean.Meta.getFVarFromUserName `F'),
      (← Lean.Meta.getFVarFromUserName `hsmall),
      he,
      (← Lean.Meta.getFVarFromUserName `hf),
      (← Lean.Meta.getFVarFromUserName `hp)]
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `hn) args
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input at argument {app.getAppNumArgs}"
      | .error (.other msg) => throwError "{msg}"
      | .error _ => throwError "Kernel rejected the application"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The verified application has a different result type"
    return proof

end DufetelleMath.MathematicalFinance
