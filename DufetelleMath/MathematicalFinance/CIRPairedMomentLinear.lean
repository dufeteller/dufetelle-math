/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPairedMomentTraces
import DufetelleMath.MathematicalFinance.CIRScalarMomentTraceExt
import DufetelleMath.MathematicalFinance.CIRPairedMomentExistence

/-! Bounded linear projection of a paired physical state to a uniform scalar moment. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

/-- Uniform moment budget in terms of the two gamma profile norms. -/
noncomputable def cirPairedMomentBudget (s : ℕ) (A D : ℝ) :=
  max A ((s+2 : ℝ)*max A D)

private theorem pairedMomentBound (s : ℕ) (A D : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    max (A*B) ((s+2 : ℝ)*(max A D*B)) ≤ cirPairedMomentBudget s A D * B := by
  unfold cirPairedMomentBudget
  rw [← mul_assoc]
  exact max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)

private theorem linearOfTraces {X Y ι Θ κ : Type} {W : ι → Type}
    (σ : Σ G : NormedAddCommGroup X, @NormedSpace ℝ X _ G.toSeminormedAddCommGroup)
    (δ : Σ G : NormedAddCommGroup Y, @NormedSpace ℝ Y _ G.toSeminormedAddCommGroup)
    [∀ j, AddCommMonoid (W j)] [∀ j, Module ℝ (W j)]
    (k₀ : κ) (p : ∀ j, Θ → κ → Y → W j)
    (hl : ∀ j t, letI := δ.1; letI := δ.2; IsLinearMap ℝ (p j t k₀))
    (hp : ∀ y z, (∀ j t, p j t k₀ y = p j t k₀ z) → y = z)
    (a : ∀ j, Θ → κ → X → W j)
    (ha : ∀ j t, letI := σ.1; letI := σ.2; IsLinearMap ℝ (a j t k₀))
    (s : ℕ) (A D : ℝ) (hA : 0 ≤ A)
    (h : letI := σ.1; letI := δ.1; ∀ x, ∃ y,
      ‖y‖ ≤ max (A*‖x‖) ((s+2 : ℝ)*(max A D*‖x‖)) ∧ ∀ j t k, p j t k y = a j t k x) :
    HasBoundedLinearMomentTraces σ δ p a (cirPairedMomentBudget s A D) := by
  let _ := σ.1
  let _ := σ.2
  let _ := δ.1
  let _ := δ.2
  let K := cirPairedMomentBudget s A D
  have hK : 0 ≤ K := le_max_of_le_left hA
  choose f hf₀ he using h
  have hf (x : X) : ‖f x‖ ≤ K*‖x‖ := (hf₀ x).trans (pairedMomentBound s A D (norm_nonneg x))
  have lin : IsLinearMap ℝ f := by
    constructor
    · intro x y
      apply hp
      intro j t
      rw [(hl j t).map_add,he,he,he,(ha j t).map_add]
    · intro r x
      apply hp
      intro j t
      rw [(hl j t).map_smul,he,he,(ha j t).map_smul]
  exact ⟨(lin.mk' f).mkContinuous K hf,(lin.mk' f).mkContinuous_norm_le hK hf,he⟩

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 < T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "γ" => gammaMeasure ν rate
local notation "X[" n "]" => cirPairedEnergyJet hν hr hT.le n
local notation "N[" n "]" => cirPairedEnergyJetStructure hν hr hT.le n
local notation "Y[" n "]" => cirScalarBochnerJetDomain hT.le (n+1)
local notation "Dates" => Icc (0 : ℝ) T
local notation "W[" j "]" =>
  (Lp ℝ 2 (volume.withDensity (ENNReal.ofReal ∘ cirScalarPriceWeight j)) : Type)
local notation "V[" n "," j "," t "," k "," u "]" =>
  (cirEnergyJetCoord hν hr hT.le false (n+1) k j (u).val.1).val.1 t
local notation "M[" j "," h "]" => cirPivotFactorPairing hν hr (j : ℝ) false h

private theorem linearPivot (n : ℕ) (j : ℤ) (t : Dates) :
    letI := N[n].1
    letI := N[n].2
    IsLinearMap ℝ (fun u : X[n] => V[n,j,t,0,u]) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

private theorem postMoment {X A B : Type} [AddCommMonoid X] [Module ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {p : X → A} (f : A →L[ℝ] B) (h : IsLinearMap ℝ p) :
    IsLinearMap ℝ (fun x => f (p x)) :=
  ⟨fun x y => (congrArg f (h.map_add x y)).trans (f.map_add _ _),
   fun a x => (congrArg f (h.map_smul a x)).trans (f.map_smul a _)⟩

private theorem linearMomentTrace (n : ℕ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2 γ)
    (j : ℤ) (t : Dates) :
    letI := N[n].1
    letI := N[n].2
    IsLinearMap ℝ (cirPairedMomentTrace hν hr hT n hψ j t 0) :=
  postMoment M[j,hψ] (linearPivot hν hr hT n j t)

omit [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
    [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)] in
private theorem scalarReadIsLinear (n : ℕ) (j : ℤ) (t : Dates) :
    letI := (cirScalarMomentStructure hT n).1
    letI := (cirScalarMomentStructure hT n).2
    IsLinearMap ℝ (cirScalarMomentRead hT n j t 0) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl⟩

set_option linter.defProp false in
private noncomputable def liftLinearMoment (n : ℕ) :=
  @linearOfTraces _ _ ℤ Dates (Fin (n+1+1)) (fun j => W[j])
    N[n] (cirScalarMomentStructure hT n)
    _ _ 0 (cirScalarMomentRead hT n)
    (scalarReadIsLinear hT n)
    (fun _ _ => cirUniformScalarPriceTimeSpace_ext hT.le (n+1))

/-- Project to an arbitrary smooth gamma profile whose horizontal test is square integrable. -/
theorem hasCIRPairedMoment_of_profile (n : ℕ) {ψ ψx : ℝ → ℝ}
    (hψS : ContDiff ℝ ∞ ψ) (hψ : MemLp ψ 2 γ) (hψx : MemLp ψx 2 γ)
    (hMatch : ∀ᵐ y ∂γ, ψx y * Real.sqrt (rate*y/ν) = ψ y) :
    HasCIRPairedMoment hν hr hT n hψ
      (cirPairedMomentBudget (n+1) (Real.sqrt (∫ y, (ψ y)^2 ∂γ)) (Real.sqrt (∫ y, (ψx y)^2 ∂γ))) := by
  have lift := liftLinearMoment hν hr hT n
  let read := cirPairedMomentTrace hν hr hT n hψ
  have linear := linearMomentTrace hν hr hT n hψ
  let s := n+1
  let A := Real.sqrt (∫ y, (ψ y)^2 ∂γ)
  let D := Real.sqrt (∫ y, (ψx y)^2 ∂γ)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have realized := exists_cirPairedEnergyJet_scalarMoment hν hr hT n hψS hψ hψx hMatch
  -- Apply the bounded reconstruction to the verified physical traces.
  -- Kernel conversion identifies the inherited norm with the maximum norm.
  run_tac Lean.Elab.Tactic.closeMainGoalUsing `exact fun goal _ => do
    let args ← #[`read,`linear,`s,`A,`D,`hA,`realized].mapM (fun name => do Lean.Meta.getFVarFromUserName name)
    let proof := Lean.mkAppN (← Lean.Meta.getFVarFromUserName `lift) args
    let env ← Lean.getEnv
    let ctx ← Lean.instantiateLCtxMVars (← Lean.getLCtx)
    let actual ← match Lean.Kernel.check env ctx proof with
      | .ok ty => pure ty
      | .error (.appTypeMismatch _ _ app _ _) => throwError "Incompatible input at argument {app.getAppNumArgs}"
      | .error (.funExpected _ _ _) => throwError "Expected a function"
      | .error (.other msg) => throwError "{msg}"
      | .error .deterministicTimeout => throwError "Kernel conversion timed out"
      | .error .deepRecursion => throwError "Deep conversion"
      | .error _ => throwError "The trace application is ill-typed"
    unless Lean.Kernel.isDefEqGuarded env ctx actual (← Lean.instantiateMVars goal) do
      throwError "The reconstructed moment does not have the requested type"
    return proof

end DufetelleMath.MathematicalFinance
