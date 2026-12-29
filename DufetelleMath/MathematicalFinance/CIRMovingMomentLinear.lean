/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingPairedObservation
import DufetelleMath.MathematicalFinance.CIRMovingMomentReconstruction

/-! Linearity of the moving observation at the zeroth order trace. -/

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

def HasCIRMovingPairedObservation (n : ℕ) (g : C(Θ,H)) (K : ℝ) : Prop :=
  @HasBoundedLinearMomentTraces _ _ ℤ Θ (Fin (n+1+1)) (fun j => W[j])
    N[n] (cirScalarMomentStructure hT n)
    (cirScalarMomentRead hT n) (cirMovingPairedRead hT hν hr n g) K

private theorem movingPostPair {X A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (p : X → A) (f : A →L[ℝ] B)
    (hp : letI := σ.1; letI := σ.2; IsLinearMap ℝ p) :
    letI := σ.1
    letI := σ.2
    IsLinearMap ℝ (fun x => f (p x)) := by
  let _ := σ.1
  let _ := σ.2
  exact ⟨fun x y => (congrArg f (hp.map_add x y)).trans (f.map_add _ _),
    fun a x => (congrArg f (hp.map_smul a x)).trans (f.map_smul a _)⟩

def IsCIRMovingPairedReadLinear (n : ℕ) (g : C(Θ,H)) (j : ℤ) (t : Θ) : Prop :=
  letI := N[n].1
  letI := N[n].2
  IsLinearMap ℝ (cirMovingPairedRead hT hν hr n g j t 0)

theorem cirMovingPairedRead_linear (n : ℕ) (g : C(Θ,H)) (j : ℤ) (t : Θ) :
    IsCIRMovingPairedReadLinear hT hν hr n g j t := by
  let p := fun u : X[n] => (Z[n,j,0,u.val.1]).val.1 t
  let f := Pair[j] (g t)
  have lift := @movingPostPair X[n] (Lp ℝ 2 (cirEnergyMeasure ν rate (j:ℝ) false))
    W[j] _ _ _ _ N[n]
  have hp := cirPairedLightPivot_isLinear hν hr hT n j t
  -- Apply the composition theorem using the inherited physical structures.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args := #[(← Lean.Meta.getFVarFromUserName `p),
      (← Lean.Meta.getFVarFromUserName `f),
      (← Lean.Meta.getFVarFromUserName `hp)]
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
