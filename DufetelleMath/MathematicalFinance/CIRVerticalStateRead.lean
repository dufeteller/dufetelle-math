/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRVerticalSourceRead
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetProjections

/-! Linear energy and gradient observations on the heavy bands. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformMomentJetGroup cirUniformMomentJetSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "μ[" i "]" => cirEnergyMeasure ν rate (i : ℝ) true
local notation "H[" i "]" => (Lp ℝ 2 μ[i] : Type)
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate μ[i] : Type)
local notation "P[" i "]" => (Lp H[i] 2 τ : Type)
local notation "W[" i "]" => (Lp (H[i] × H[i]) 2 τ : Type)
local notation "A[" i "," d "]" => @cirClosedEnergyGraph_component ν rate μ[i] (ι₁ i) d
local notation "D" => cirFactorDirections T
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT ι₀ ι₁ n
local notation "Y[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "σ[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT ι₀ ι₁ n
local notation "δ[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "Z[" n "," i "," u "]" => (cirEnergyJetCoord hν hr hT true n 0 i (u).val.2).val.2
local notation "K[" ξ "," ε "]" => cirFactorCurrentBound ν rate ξ ε
local notation "M[" ξ "," p "]" =>
  cirVerticalCurrentValue ν rate hT ξ (cirFactorDirectionE p) (cirFactorDirectionB p)

local notation "R[" n "]" => @cirVerticalSourceRead ν rate T hν hr ι₀ ι₁ n
local notation "L[" n "," d "]" => @cirVerticalStateRead ν rate T hν hr hT ι₀ ι₁ n d
omit [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
    [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)] in
private theorem read_heavy {L H A B C : Type}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (P : Submodule ℝ (L × H)) (G : Submodule ℝ (A × B)) (z : H → G)
    (hz : IsLinearMap ℝ z) (F : B →L[ℝ] C) :
    IsVerticalReadLinear (E := P) ⟨P.normedAddCommGroup,P.normedSpace⟩
      (fun x : P => F (z x.val.2).val.2) := by
  let r : (G : Type) →ₗ[ℝ] B :=
    (LinearMap.snd ℝ A B).comp G.subtype
  let s : (P : Type) →ₗ[ℝ] H :=
    (LinearMap.snd ℝ L H).comp P.subtype
  exact (F.toLinearMap.comp (r.comp ((hz.mk' z).comp s))).isLinear

set_option linter.defProp false in
private noncomputable abbrev read_time {T : ℝ} {L H V W : Type}
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  @read_heavy L H (C(Icc (0 : ℝ) T,W)) (Lp V 2 (volume.restrict (Ioc 0 T)))
    (Lp W 2 (volume.restrict (Ioc 0 T))) _ _ _ _ (by infer_instance) (by infer_instance)
    (by infer_instance) (by infer_instance) (by infer_instance) (by infer_instance)

local notation "A₀[" w "," n "]" => cirUniformTimeEnergyPriceNormedGroup (zero_lt_one.trans hν) hr hT w n
local notation "D₀[" w "," n "]" => cirUniformTimeEnergyPriceNormedSpace (zero_lt_one.trans hν) hr hT w n

/-- Linearity at fixed order and band in the native normed structure. -/
def IsVerticalStateReadLinear (n : ℕ) (d : Fin 3) (i : ℤ) : Prop :=
  @IsVerticalReadLinear X[n] P[i] _ _ σ[n] (L[n,d] i)

theorem cirVerticalStateRead_linear (n : ℕ) (d : Fin 3) (i : ℤ) :
    IsVerticalStateReadLinear hν hr hT n d i := by
  let F := (A[i,d]).compLpL 2 τ
  let z := cirEnergyJetCoord hν hr hT true n 0 i
  have hz := isLinearMap_cirEnergyJetCoord hν hr hT true n 0 i
  let S := cirTwoWeightTimeEnergyPriceSpace hν hr hT n
  let G := timeContinuousImageGraph hT A[i,0]
  let Left : Type := cirWeakEnergyJet hν hr hT false (n+1)
  let Right : Type := cirWeakEnergyJet hν hr hT true n
  let Graph : Type := V[i]
  let Pivot : Type := H[i]
  let gL := A₀[false,n+1]
  let dL := D₀[false,n+1]
  let gR := A₀[true,n]
  let dR := D₀[true,n]
  let gA : NormedAddCommGroup Graph := inferInstance
  let dA : NormedSpace ℝ Graph := inferInstance
  let gB : NormedAddCommGroup Pivot := inferInstance
  let dB : NormedSpace ℝ Pivot := inferInstance
  have lift := @read_time
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[
      `T,`Left,`Right,`Graph,`Pivot,`gL,`dL,`gR,`dR,
      `gA,`dA,`gB,`dB,`S,`G,`z,`hz,`F].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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
