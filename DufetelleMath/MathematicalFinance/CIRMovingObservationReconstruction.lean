/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingMomentLinear

/-! Bounded linear maps for time-dependent gamma observations at all price orders. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

open ProbabilityTheory

variable {ν rate T d : ℝ} {ψ ψx : ℝ → ℝ}
local notation "γ" => gammaMeasure ν rate
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "τ" => volume.restrict (Ioc (0:ℝ) T)
variable (hT : 0 < T) (α : C(Icc (0:ℝ) T,ℝ)) (hd : 0 < d) (ha : ∀ t, d ≤ α t)
local notation "pt" => clampTimeInterval hT.le
local notation "P[" h "," t "]" => cirMovingGammaClass h (hd.le.trans (ha t))
variable (hν : 1 < ν) (hr : 0 < rate)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j:ℝ) true)]
attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace
attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace
attribute [local instance] scalarUniformAmbientTower scalarUniformGroup scalarUniformNormedSpace scalarUniformModule
set_option backward.isDefEq.respectTransparency false
local notation "X[" n "]" => cirPairedEnergyJet hν hr hT.le n
local notation "N[" n "]" => cirPairedEnergyJetStructure hν hr hT.le n
local notation "Y[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "Z[" n "," j "," k "," u "]" => cirEnergyJetCoord hν hr hT.le false (n+1) k j u
local notation "Pair[" j "]" => cirVariableGammaPivotPairing hν hr (j:ℝ) false
local notation "path[" h "]" => cirMovingGammaPath α hd ha h

theorem cirMovingObservation_of_profiles (n : ℕ) (g : C(Θ,H)) (b bx : Lp H ⊤ τ)
    (hg : (fun t => g (pt t)) =ᵐ[τ] b)
    (hs : ∀ᵐ t ∂τ, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ b t =ᵐ[γ] f)
    (hm : ∀ᵐ t ∂τ, ∀ᵐ y ∂γ, bx t y*Real.sqrt (rate*y/ν) = b t y)
    {A : ℝ} (hA : 0 ≤ A) (he : ‖g‖ ≤ A) :
    HasCIRMovingPairedObservation hT hν hr n g
      (max A (((n+1 : ℕ)+2 : ℝ)*max ‖b‖ ‖bx‖)) := by
  have lift :=
    @boundedLinearMomentTraces_of_realization _ _ ℤ Θ (Fin (n+1+1)) (fun j => W[j])
      N[n] (cirScalarMomentStructure hT n)
      _ _ 0 (cirScalarMomentRead hT n)
      (cirScalarMomentRead_isLinear hT n)
      (fun _ _ => cirUniformScalarPriceTimeSpace_ext hT.le (n+1))
  let read := cirMovingPairedRead hT hν hr n g
  have linear := cirMovingPairedRead_linear hT hν hr n g
  let s := n+1
  let C := ‖g‖
  let D := max ‖b‖ ‖bx‖
  have realized := exists_cirMovingPairedObservation hT hν hr n g b bx hg hs hm
  -- Apply the proved trace reconstruction with the inherited normed structures.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args := #[(← Lean.Meta.getFVarFromUserName `read),
      (← Lean.Meta.getFVarFromUserName `linear),
      (← Lean.Meta.getFVarFromUserName `s),
      (← Lean.Meta.getFVarFromUserName `A),
      (← Lean.Meta.getFVarFromUserName `C),
      (← Lean.Meta.getFVarFromUserName `D),
      (← Lean.Meta.getFVarFromUserName `hA),
      (← Lean.Meta.getFVarFromUserName `he),
      (← Lean.Meta.getFVarFromUserName `realized)]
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
