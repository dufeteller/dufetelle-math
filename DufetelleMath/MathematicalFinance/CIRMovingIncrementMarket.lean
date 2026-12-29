/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingIncrementBranch
import DufetelleMath.MathematicalFinance.CIRMovingRealizedMarket

/-! Analytic dependence of the increment pair identifying every realized transition law. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {ν rate T a₀ a₁ r B ξ : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  (s : CIRMovingSurfaceAt a₀ a₁ r)
local notation "Θ" => Icc (0:ℝ) T
local notation "T₀" => cirMovingCommonDuration hν hr a₀ a₁ r B ξ
local notation "α" => cirMovingInitialTilt (T := T) hν hr a₀ a₁ r B ξ

variable (hT : 0 < T) (ht : T ≤ cirMovingCommonDuration hν hr a₀ a₁ r B ξ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]
  {n : ℕ} {a ρ : Icc (0:ℝ) T → ℝ → ℝ} {M b : ℝ}
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Jet[" f "]" => cirPointwiseCorrelationJet hT.le (f)
local notation "hα" => cirMovingInitialTilt_upper hν hr s ht
local notation "hδ" => cirMovingInitialTilt_pos hν hr s
local notation "ha" => cirMovingInitialTilt_lower hν hr s ht

local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j:ℝ) T)

local notation "B₀" => fun t x => a t x / 2 * Real.sqrt (rate / ν)
local notation "B₁" => fun t x => cirMovingMarketDrift a b t x * Real.sqrt (rate / ν)
local notation "C₀" => cirMovingMarketTransport a ρ ν rate ξ
local notation "C₁" => cirMovingMarketCovarianceValue ρ a b ν rate ξ

local notation "Z₀" => CIRWeakMarket T (n+1)
local notation "X" => cirPairedEnergyJet hν hr hT.le n
local notation "Rel[" v "]" => fun tx : Θ × ℝ => cirWeakMarketValue v tx / a tx.1 tx.2

variable (hs : 2 ≤ n+1) (h : CIRMovingMarketData n a ρ a₀ a₁ r)
  (hb : CIRMovingMarketBounds a ρ b ν rate ξ B)
local notation "Fw[" η "]" => (fun (v : Z₀) (x : X) =>
  IsCIRMovingCalibratedFlow hν hr hT n 0 h.surface (h.drifts hb 0) ht hs b hδ ha η Rel[v] x)
local notation "Prop₀[" P "," η "," v "," x "]" => IsCIRMovingAdditiveState
  hν hr hT α hα hδ ha n hs Jet[B₀] Jet[B₁] Jet[C₀] Jet[C₁] P a (cirIncrementJetTolerance η) v x

local notation "Good[" P "," η "]" => (fun (v : Z₀) (x : X) =>
  Prop₀[P,η,v,x] ∧ IsCIRMovingPositiveTrace hν hr hT α n x ∧
  IsCIRMovingRealizedState hν hr s hT ht hs h hb η v x)

/-- A single analytic choice of both scalar increments for the realized
branch. The matching condition uses the original unweighted observations. -/
def HasCIRMovingIncrementMarket (P : Eqn) (ε η : ℝ) : Prop :=
  HasCIRMovingIncrementBranch hν hr hT α hδ ha n hs a ε (cirIncrementJetTolerance η) Good[P,η]

theorem HasCIRMovingRealizedMarket.increments {M H K R d ε η γ : ℝ}
    (hj : HasCIRMovingSourceJet hT.le τ ν rate ξ b a ρ n M)
    (P : Eqn) (hH : 0 ≤ H) (hη : 0 < η) (hd : K * ε < d)
    (hrad : IsCIRMovingBranchRadius hν hr n M H R d γ)
    (hi : R ≤ BanachLSV.cirIncrementRadius (cirRescaledMomentBudget ν n)
      (cirIncrementJetTolerance η))
    (hsmall : H * (cirMovingCenterBudget hν hr n M * Real.sqrt T) ≤ γ)
    (hu : HasCIRMovingRealizedMarket hν hr s hT ht hs h hb M P H K R d ε η) :
    HasCIRMovingIncrementMarket hν hr s hT ht hs h hb P ε η := by
  have hc : IsCIRMovingSmallCenter hν hr hT α hα n hs
      Jet[B₀] Jet[B₁] Jet[C₀] Jet[C₁] H γ := by
    intro y hy
    have hz := cirScalarPriceTimeAlgebra_one_center hT n hs
    have hbound := hz.norm_movingPureSource_le hν hr n hj.price hj.drift hj.transport hj.covariance hy
    exact (mul_le_mul_of_nonneg_left hbound hH).trans hsmall
  have lift := HasCIRMovingAdditiveBranchWith.increments hν hr hT α hα hδ ha n hs
    Jet[B₀] Jet[B₁] Jet[C₀] Jet[C₁]
    (cirMovingPureSourceBudget hν hr n M) (cirPairedPhysicalSourceBudget ν rate n M 0 M)
    P H a K R d ε (cirIncrementJetTolerance η) γ (cirIncrementJetTolerance_pos hη) hd
    hrad hi hc Good[P,η]
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args := #[(← Lean.Meta.getFVarFromUserName `hu)]
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) args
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
