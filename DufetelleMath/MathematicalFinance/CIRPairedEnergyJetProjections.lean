/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PairedJetLinearity
import DufetelleMath.MathematicalFinance.CIRPairedEnergyJetLinearity

/-! Reconstruction of a bounded physical two-weight price jet from its linear coordinates. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

namespace DufetelleMath.Analysis

/-- Pair two rows of separating linear coordinates without synthesizing any
continuous linear map on the ambient product. -/
theorem exists_linearOperator_of_pairedRows
    {X Y Z ι κ J : Type*} {U V : J → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [∀ j, NormedAddCommGroup (U j)] [∀ j, NormedSpace ℝ (U j)]
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    (P : Submodule ℝ (Y × Z)) (p : ι → ∀ j, Y → U j) (q : κ → ∀ j, Z → V j)
    (lp : ∀ i j, IsLinearMap ℝ (p i j)) (lq : ∀ i j, IsLinearMap ℝ (q i j))
    (hp : ∀ y z, (∀ i j, p i j y = p i j z) → y = z)
    (hq : ∀ y z, (∀ i j, q i j y = q i j z) → y = z)
    (a : ι → ∀ j, X → U j) (b : κ → ∀ j, X → V j)
    (ha : ∀ i j, IsLinearMap ℝ (a i j)) (hb : ∀ i j, IsLinearMap ℝ (b i j))
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, ∃ y : P, max ‖y.val.1‖ ‖y.val.2‖ ≤ K*‖x‖ ∧
        (∀ i j, p i j y.val.1 = a i j x) ∧ (∀ i j, q i j y.val.2 = b i j x)) :
    ∃ S : X →L[ℝ] (P : Type _), ‖S‖ ≤ K ∧ ∀ x,
        (∀ i j, p i j (S x).val.1 = a i j x) ∧ (∀ i j, q i j (S x).val.2 = b i j x) := by
  have he (y z : P) (h₀ : ∀ k : ι × J, p k.1 k.2 y.val.1 = p k.1 k.2 z.val.1)
      (h₁ : ∀ k : κ × J, q k.1 k.2 y.val.2 = q k.1 k.2 z.val.2) : y = z :=
    Subtype.ext (Prod.ext (hp _ _ (fun i j => h₀ (i,j))) (hq _ _ (fun i j => h₁ (i,j))))
  have h₀ (k : ι × J) : IsLinearMap ℝ (fun y : P => p k.1 k.2 y.val.1) :=
    ⟨fun y z => (lp k.1 k.2).map_add y.val.1 z.val.1,fun r y => (lp k.1 k.2).map_smul r y.val.1⟩
  have h₁ (k : κ × J) : IsLinearMap ℝ (fun y : P => q k.1 k.2 y.val.2) :=
    ⟨fun y z => (lq k.1 k.2).map_add y.val.2 z.val.2,fun r y => (lq k.1 k.2).map_smul r y.val.2⟩
  have hS := exists_continuousLinearMap_of_two_observations
    (U := fun k : ι × J => U k.2) (V := fun k : κ × J => V k.2)
    (fun k (y : P) => p k.1 k.2 y.val.1) (fun k (y : P) => q k.1 k.2 y.val.2)
    h₀ h₁ he (fun k => a k.1 k.2) (fun k => b k.1 k.2) (fun k => ha k.1 k.2) (fun k => hb k.1 k.2)
    hK (fun x => ⟨(h x).choose,(h x).choose_spec.1,fun k => (h x).choose_spec.2.1 k.1 k.2,
      fun k => (h x).choose_spec.2.2 k.1 k.2⟩)
  exact ⟨hS.choose,hS.choose_spec.1,fun x => ⟨fun i j => (hS.choose_spec.2 x).1 (i,j),
    fun i j => (hS.choose_spec.2 x).2 (i,j)⟩⟩

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

private abbrev IsJetObservationLinear {Y U : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (p : Y → U) : Prop := IsLinearMap ℝ p

private theorem linearJetOfPackage {I F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℤ → Type} [∀ j, NormedAddCommGroup (G j)] [∀ j, NormedSpace ℝ (G j)]
    (K : Submodule ℝ (lp G ⊤)) (n : ℕ) {value deriv : I → (K : Type) →L[ℝ] F}
    (J : WeakFiniteJetPackage n value deriv) (i : Fin (n+1)) (j : ℤ)
    (A : NormedAddCommGroup (J.carrier : Type))
    (D : @NormedSpace ℝ (J.carrier : Type) _ A.toSeminormedAddCommGroup)
    (hA : A = J.normedGroup) (hD : HEq D J.normedSpace)
    (p : ↥(J.carrier) → G j) (hp : p = fun z => (z.val.val i).val.val j) :
    @IsJetObservationLinear _ (G j) A D _ _ p := by
  subst A
  have he : D = J.normedSpace := eq_of_heq hD
  subst D
  subst p
  exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

attribute [local instance] cirUniformTimePriceSpaceEnergyGroup cirUniformTimePriceSpaceEnergySpace
  cirUniformTimePriceSpaceGroup cirUniformTimePriceSpaceNormedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  (heavy : Bool) [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "H[" j "]" => cirClosedEnergyGraph_component ν rate μ[j] 0
local notation "G[" j "]" => timeContinuousImageGraph hT H[j]
local notation "ν₀" => lt_trans zero_lt_one hν

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "K" => cirUniformTimeEnergyFamily ν₀ hr hT heavy

private abbrev recoverJet {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) {value deriv : I → E →L[ℝ] F}
    (J : WeakFiniteJetPackage n value deriv)
    (_ : NormedAddCommGroup (J.carrier : Type)) := J

private noncomputable abbrev stateJetPackage (n : ℕ) :=
  @recoverJet _ _ _ (_) (_) (_) (_) n _ _ _ (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT heavy n)

attribute [local instance] cirUniformTimeEnergyGraphGroup cirUniformTimeEnergyGraphSpace

local notation "μ₀" => fun j : ℤ => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "S₀" => fun j : ℤ => cirClosedEnergyGraph_component ν rate (μ₀ j) 0
local notation "G₀" => fun j : ℤ => (timeContinuousImageGraph hT (S₀ j) : Type)

set_option linter.defProp false in
private noncomputable def linearPhysicalJet (n : ℕ) (i : Fin (n+1)) (j : ℤ) :=
  @linearJetOfPackage (ℤ × cirInteriorTests) (Lp ℝ 2 τ) _ _
    G₀ (fun j => (timeContinuousImageGraph hT (S₀ j)).normedAddCommGroup)
    (fun j => (timeContinuousImageGraph hT (S₀ j)).normedSpace)
    K n _ _ (stateJetPackage hν hr hT heavy n) i j
    (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT heavy n)
    (cirUniformTimeEnergyPriceNormedSpace ν₀ hr hT heavy n)
    rfl HEq.rfl

set_option linter.defProp false in
/-- Each weak jet coordinate is linear in the native normed structure. -/
noncomputable def isLinearMap_cirEnergyJetCoord (n : ℕ) (i : Fin (n+1)) (j : ℤ) :=
  linearPhysicalJet hν hr hT heavy n i j (cirEnergyJetCoord hν hr hT heavy n i j) rfl

end DufetelleMath.MathematicalFinance
