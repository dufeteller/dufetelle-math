/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingSignedInput

/-! Positivity of the total light trace on the signed solution, with the same observation and calibrated increments. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open BanachLSV
set_option backward.isDefEq.respectTransparency false
attribute [local instance] cirUniformRankedHeavyGraphGroup cirUniformRankedHeavyGraphSpace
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
  (hs : 2 ≤ n+1) (q : ℝ → ℝ)
local notation "Eqn" => (∀ i : ℤ, CIRPhysicalJetEquation ν rate (i:ℝ) T)
local notation "Sol" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "F₀[" f "]" => cirFluxJetCoord hν hr false (n+1) (f).val.1 0 j
local notation "In" => IsCIRMovingResolvedInput hν hr j s d hT hT' hs q
local notation "Pos" => IsCIRMovingGraphPositive (a₀:=a₀) (a₁:=a₁) (r:=r)
  (B:=B) (ξ:=ξ) hν hr j hT.le
local notation "R" => cirMovingPrincipalRadius hν hr a₀ a₁ r
local notation "L" => cirMovingCommonSpeed hν hr a₀ a₁ r B ξ

local notation "α" => cirMovingInitialTilt (T:=T) hν hr a₀ a₁ r B ξ
variable (b c k l : ℕ → ℝ → ℝ → ℝ)
  (hα : ∀ t, cirMovingInitialTilt (T:=T) hν hr a₀ a₁ r B ξ t ≤ rate/4)
  {δ : ℝ} (hd : 0 < δ) (ha : ∀ t, δ ≤ cirMovingInitialTilt (T:=T) hν hr a₀ a₁ r B ξ t)
local notation "P" => @IsCIRMovingPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n α hα
local notation "hp" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "hk" => (cirRelativeFactorScalarMomentProfiles hν hr).1
local notation "Read[" h "]" => cirMovingPairedRead hT hν hr n (cirMovingGammaPath α hd ha h) j
local notation "Unit₀" => cirScalarAlgebraUnit hT n hs
local notation "Path" => HasCIRMovingFluxPath hT.le ν rate s d q b c k l
local notation "Signed" => IsCIRMovingSignedState hν hr hT α hα hd ha n hs b c k l

local notation "Check" => HasCIRMovingSignedInput hν hr hT n j s d hT' hs q b c k l hα hd ha
local notation "Prove" => HasCIRMovingPhysicalPositivity hν hr hT n j s d hT' hs q

/-- All signed solutions in the increment ball have a nonnegative total
density in this center. The assertion includes all continuous time traces. -/
def HasCIRMovingSignedPositivity (ε : ℝ) (E : Eqn) : Prop :=
  ∀ (h : Θ × ℝ → ℝ) (x : X), Signed E (cirIncrementJetTolerance ε) h x →
    ∀ t : Θ, ∀ᵐ z ∂μe, 0 ≤ Real.exp ((R-L*t.val)*z.2/2) + (G[x]).val.1 t z

theorem cirMovingSigned_nonneg_of_input {ε : ℝ} (E : Eqn)
    (hcheck : Check) (hn : Prove ε E) :
    HasCIRMovingSignedPositivity hν hr hT n j hs b c k l hα hd ha ε E := by
  intro h x hstate
  -- Specialize the witness equivalence with the exact parameters of the state.
  run_tac Lean.Elab.Tactic.liftMetaTactic1 fun goal => do
    let h ← Lean.Meta.getFVarFromUserName `hstate
    let t ← Lean.instantiateMVars (← Lean.Meta.inferType h)
    let proof := Lean.mkApp (Lean.mkAppN (Lean.mkConst
      ``IsCIRMovingSignedState.witnesses) t.getAppArgs) h
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let ty ← match Lean.Kernel.check (← Lean.getEnv) ctx proof with
      | .ok ty => pure ty
      | .error _ => throwError "Different signed observations"
    let (_,g) ← (← goal.assert `hw ty proof).intro1P
    return some g
  rcases hw with ⟨p,a,v,w,b₀,b₁,f,center,pure,product,rank,he⟩
  have herm := he.2.2.1
  have hsmall := he.2.2.2.1
  have hsrc := he.2.2.2.2.2
  have hcen := hsrc.1
  have hpure := hsrc.2.1
  have hprod := hsrc.2.2.1
  have hrank := hsrc.2.2.2.1
  have hsum := hsrc.2.2.2.2.1
  have hsol := hsrc.2.2.2.2.2
  have hm := fun t => he.1 j t 0
  have hfac := fun t => he.2.1 j t 0
  have hi : In b₀ b₁ (G[x]) F₀[f] := by
    run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
      let args := #[(← Lean.Meta.getFVarFromUserName `x),
        (← Lean.Meta.getFVarFromUserName `p),
        (← Lean.Meta.getFVarFromUserName `a),
        (← Lean.Meta.getFVarFromUserName `v),
        (← Lean.Meta.getFVarFromUserName `w),
        (← Lean.Meta.getFVarFromUserName `b₀),
        (← Lean.Meta.getFVarFromUserName `b₁),
        (← Lean.Meta.getFVarFromUserName `f),
        (← Lean.Meta.getFVarFromUserName `center),
        (← Lean.Meta.getFVarFromUserName `pure),
        (← Lean.Meta.getFVarFromUserName `product),
        (← Lean.Meta.getFVarFromUserName `rank),
        (← Lean.Meta.getFVarFromUserName `herm),
        (← Lean.Meta.getFVarFromUserName `hm),
        (← Lean.Meta.getFVarFromUserName `hfac),
        (← Lean.Meta.getFVarFromUserName `hsum),
        (← Lean.Meta.getFVarFromUserName `hcen),
        (← Lean.Meta.getFVarFromUserName `hpure),
        (← Lean.Meta.getFVarFromUserName `hprod),
        (← Lean.Meta.getFVarFromUserName `hrank)]
      let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `hcheck) args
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
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args := #[(← Lean.Meta.getFVarFromUserName `b₀),
      (← Lean.Meta.getFVarFromUserName `b₁),
      (← Lean.Meta.getFVarFromUserName `x),
      (← Lean.Meta.getFVarFromUserName `f),
      (← Lean.Meta.getFVarFromUserName `hsmall),
      (← Lean.Meta.getFVarFromUserName `hsol),
      (← Lean.Meta.getFVarFromUserName `hi)]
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
