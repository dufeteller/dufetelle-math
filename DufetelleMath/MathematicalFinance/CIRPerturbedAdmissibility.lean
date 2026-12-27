/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPerturbedSignedWitnesses
import DufetelleMath.MathematicalFinance.CIRPerturbedCoefficientBall

/-! Synchronizing perturbation bounds with the analytic state and scalar jets. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [ι₀ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]
  [ι₁ : ∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) true)]

local notation "Z[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "J[" n "]" => @cirPairedFluxJet ν rate T hν hr ι₀ ι₁ n
local notation "B" => (ℕ → ℝ → ℝ → ℝ)
local notation "G[" n "]" => cirScalarMomentStructure hT n
local notation "D[" n "]" => @cirPhysicalInputStructure ν rate T hν hr ι₀ ι₁ n
local notation "E[" n "]" => @cirPairedEnergyJetStructure ν rate T hν hr hT.le ι₀ ι₁ n
local notation "X[" n "]" => @cirPairedEnergyJet ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Θ" => Icc (0 : ℝ) T
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)

local notation "Eqn" => (∀ j : ℤ, CIRPhysicalJetEquation ν rate (j : ℝ) T)

local notation "P[" n "]" => @IsCIRPairedPureSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "V[" n "]" => @IsCIRPairedProductSource ν rate T hν hr hT.le ι₀ ι₁ n
local notation "Mark[" n "]" => CIRWeakMarket T (n+1)
local notation "U[" n "]" => @IsCIRPhysicalStateSolution ν rate T hν hr hT.le ι₀ ι₁ n
local notation "D₀[" n "," hs "]" => @cirScalarPriceTimeAlgebraData T hT.le (n+1) hs
local notation "m₀" => (cirRelativeMarginalScalarMomentProfiles hν hr).1
local notation "m₁" => (cirRelativeFactorScalarMomentProfiles hν hr).1

attribute [local instance] cirJointDirectionGroup cirJointDirectionSpace

local notation "Eval[" hs "," z "]" => fun t : Θ × ℝ => scalarPriceRepresentative hT.le hs z t.1 t.2
local notation "L[" n "]" => (cirJointVarianceDirections T (n+1) : Type)
local notation "C[" n "]" => (cirFactorDirections T × L[n] × L[n])
local notation "Rel[" n "]" => Mark[n] → C[n] → X[n] → Z[n] → Z[n] → Prop

private theorem analyticRealization_mono_snd {W F X Z : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (σ : Σ M : NormedAddCommGroup X, @NormedSpace ℝ X _ M.toSeminormedAddCommGroup)
    (δ : Σ M : NormedAddCommGroup Z, @NormedSpace ℝ Z _ M.toSeminormedAddCommGroup)
    [hx : CompleteNormedState σ] [hz : letI := δ.1; CompleteSpace Z]
    (P Q : W → F → X → Z → Z → Prop)
    (h : ∀ᶠ u in 𝓝 (0 : F), ∀ w x a b, P w u x a b → Q w u x a b) :
      letI := σ.1
      letI := σ.2
      letI := δ.1
      letI := δ.2
      (∃ f : W × F → X × Z × Z, IsAnalyticRealization (fun w z => P w.1 w.2 z.1 z.2.1 z.2.2) f) →
      ∃ f : W × F → X × Z × Z, IsAnalyticRealization (fun w z => Q w.1 w.2 z.1 z.2.1 z.2.2) f := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  let _ : CompleteSpace X := hx
  intro hp
  obtain ⟨f,hf⟩ := hp
  have he : Tendsto (fun w : W × F => w.2) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  exact ⟨f,hf.mono ((he.eventually h).mono fun w hw z => hw w.1 z.1 z.2.1 z.2.2)⟩

theorem HasCIRPerturbedJetBranch.mono (n : ℕ) {P Q : Rel[n]}
    (hp : HasCIRPerturbedJetBranch hν hr hT n P)
    (h : ∀ᶠ u in 𝓝 (0 : C[n]), ∀ w x a b, P w u x a b → Q w u x a b) :
    HasCIRPerturbedJetBranch hν hr hT n Q := by
  have lift := @analyticRealization_mono_snd Mark[n] C[n] X[n] Z[n] _ _ _ _
    E[n] G[n] (completeSpace_cirPairedEnergyJet hν hr hT.le n)
    (completeSpace_cirUniformScalarPriceTimeSpace hT.le (n+1)) P Q
  -- Apply the proved implication to its witnesses. Kernel conversion checks
  -- the inherited normed structures without elaborator instance search.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let vars ← #[`h,`hp].mapM (fun name => do return (← Lean.Meta.getFVarFromUserName name))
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

/-- Bounds for every admissible value of the reference correlation, including zero. -/
def IsCIRAdmissiblePerturbation (ν rate ξ r δ : ℝ) (n : ℕ) (u : C[n]) : Prop :=
  ‖u‖ ≤ δ ∧ ∀ (t : Θ) (x y ρ₀ : ℝ), 0 ≤ y → |ρ₀| ≤ r →
    IsCIRPerturbedCoefficientPoint (ξ^2*rate/2) (ν/rate) ξ r δ y
      (cirFactorDirectionB u.1 t y) (cirFactorDirectionE u.1 t y)
      (cirJointVarianceValue u.2.1 t (x,y)) (cirJointVarianceValue u.2.2 t (x,y)) ρ₀

theorem HasCIRPerturbedJetBranch.coefficients (n : ℕ) {P : Rel[n]} {ξ r δ : ℝ}
    (hδ : IsCIRPerturbedCoefficientBall (ξ^2*rate/2) (ν/rate) ξ r δ)
    (hp : HasCIRPerturbedJetBranch hν hr hT n P) :
    HasCIRPerturbedJetBranch hν hr hT n (fun h u x w y =>
      P h u x w y ∧ IsCIRAdmissiblePerturbation ν rate ξ r δ n u) := by
  refine HasCIRPerturbedJetBranch.mono hν hr hT n hp ?_
  have h : ∀ᶠ u in 𝓝 (0 : C[n]), ‖u‖ ≤ δ :=
    (eventually_mem_set.mpr (Metric.closedBall_mem_nhds (0 : C[n]) hδ.radius_pos)).mono
      fun _ hu => mem_closedBall_zero_iff.mp hu
  exact h.mono fun u hu _ _ _ _ h' =>
    ⟨h',hu,fun t x y _ hy he => hδ.coefficients u hu t x y hy he⟩

end DufetelleMath.MathematicalFinance
