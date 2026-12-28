/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.PairedJetLinearity
import DufetelleMath.MathematicalFinance.CIRUniformPhysicalPriceJet

/-! Reconstruction of a bounded physical two-weight price jet from its linear coordinates. -/

open MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

namespace DufetelleMath.Analysis

/-- A bounded linear solution with its prescribed coordinates on both factors. -/
abbrev HasBoundedLinearPairedCoordinates
    {X Y Z ι κ : Type*} {U : ι → Type*} {V : κ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace ℝ (U i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (P : Submodule ℝ (Y × Z)) (p : ∀ i, Y →L[ℝ] U i) (q : ∀ j, Z →L[ℝ] V j)
    (a : ∀ i, X → U i) (b : ∀ j, X → V j) (K : ℝ) : Prop :=
    ∃ S : X →L[ℝ] (P : Type _), ‖S‖ ≤ K ∧ ∀ x,
        (∀ i, p i (S x).val.1 = a i x) ∧ (∀ j, q j (S x).val.2 = b j x)

/-- Linear coordinates on each of two factors determine a bounded map into their common
submodule whenever the pointwise preimages have a uniform bound. -/
theorem exists_continuousLinearMap_of_pairedCoordinates
    {X Y Z ι κ : Type*} {U : ι → Type*} {V : κ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [∀ i, NormedAddCommGroup (U i)] [∀ i, NormedSpace ℝ (U i)]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (P : Submodule ℝ (Y × Z)) (p : ∀ i, Y →L[ℝ] U i) (q : ∀ j, Z →L[ℝ] V j)
    (hp : ∀ y z, (∀ i, p i y = p i z) → y = z)
    (hq : ∀ y z, (∀ j, q j y = q j z) → y = z)
    (a : ∀ i, X → U i) (b : ∀ j, X → V j)
    (ha : ∀ i, IsLinearMap ℝ (a i)) (hb : ∀ j, IsLinearMap ℝ (b j))
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, ∃ y : P, ‖y‖ ≤ K*‖x‖ ∧
        (∀ i, p i y.val.1 = a i x) ∧ (∀ j, q j y.val.2 = b j x)) :
    HasBoundedLinearPairedCoordinates P p q a b K := by
  have hExt (y z : P) (h₀ : ∀ i, p i y.val.1 = p i z.val.1) (h₁ : ∀ j, q j y.val.2 = q j z.val.2) : y = z :=
    Subtype.ext (Prod.ext (hp _ _ h₀) (hq _ _ h₁))
  refine exists_continuousLinearMap_of_two_observations
    (fun i (y : P) => p i y.val.1) (fun j (y : P) => q j y.val.2) ?_ ?_ hExt a b ha hb hK h
  · intro i
    exact ⟨fun y z => map_add (p i) y.val.1 z.val.1, fun r y => map_smul (p i) r y.val.1⟩
  · intro j
    exact ⟨fun y z => map_add (q j) y.val.2 z.val.2, fun r y => map_smul (q j) r y.val.2⟩

end DufetelleMath.Analysis

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirCenterPriceEnergyJetGroup cirCenterPriceEnergyJetSpace

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  (heavy : Bool) [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "μ[" j "]" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "H[" j "]" => cirClosedEnergyGraph_component ν rate μ[j] 0
local notation "Z[" j "]" => cirJetZeroGraph (T := T) (ν := ν) (rate := rate) heavy j
local notation "E[" j "]" => cirJetTrace (ν := ν) (rate := rate) hT heavy j
local notation "O[" j "," g "]" => cirJetOrbit hν hr heavy j g

/-- Every traced derivative in a band depends linearly on the data for a linear smooth orbit. -/
theorem isLinearMap_cirJetTrace_iteratedDeriv (n : ℕ) (j : ℤ)
    (g : X → Z[j]) (hLin : IsLinearMap ℝ g)
    (hSmooth : ∀ x, ContDiff ℝ n O[j,g x]) (i : Fin (n+1)) :
    IsLinearMap ℝ (fun x => E[j] (iteratedDeriv i.1 O[j,g x] 0)) :=
  isLinearMap_observed_iteratedDeriv (cirZeroTracePriceShift hν hr (j : ℝ) heavy)
    (zeroTraceTimeEnergyEmbedding hT H[j]) g hLin hSmooth (Nat.lt_succ_iff.mp i.isLt)

end DufetelleMath.MathematicalFinance
