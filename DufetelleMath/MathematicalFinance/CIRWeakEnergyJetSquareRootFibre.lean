/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRSquareRootFibreBochnerJet
import DufetelleMath.MathematicalFinance.CIRWeakEnergyJetAssembly

/-! The additional price derivative of every uniformly localized physical energy jet. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

attribute [local instance] cirUniformTimePriceSpaceEnergyGroup cirUniformTimePriceSpaceEnergySpace
  cirUniformTimePriceSpaceGroup cirUniformTimePriceSpaceNormedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "ν₀" => zero_lt_one.trans hν
local notation "γ" => (gammaMeasure ν rate).withDensity (fun y => ENNReal.ofReal (if heavy then 1+y else 1))
local notation "H" => (Lp ℝ 2 γ : Type)
local notation "ω[" j "]" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight (j : ℝ))
local notation "W[" j "]" => (Lp H 2 ω[j] : Type)
local notation "E" => cirUniformTimeEnergyPriceTest ν₀ hr hT heavy
local notation "D" => cirUniformTimeEnergyWeakDerivativeTest ν₀ hr hT heavy
local notation "Y[" n "]" => cirWeakEnergyJet hν hr hT heavy n
local notation "Z[" n "," j "," u "]" => fun k => (cirEnergyJetCoord hν hr hT heavy n k j u).val.2
local notation "K" => max (Real.sqrt (2*(if heavy then ν+1 else ν)/rate + 4/rate^2)) (Real.sqrt (ν/rate))

private abbrev recoverPriceJet {I X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ) {value deriv : I → X →L[ℝ] Y}
    (P : WeakFiniteJetPackage n value deriv)
    (_ : NormedAddCommGroup (P.carrier : Type)) := P

private noncomputable abbrev localPriceJet (s : ℕ) :=
  @recoverPriceJet _ _ _ (_) (_) (_) (_) s _ _ _ (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT heavy s)

private theorem readLocalTests {I X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (s : ℕ) (A B : I → X →L[ℝ] Y) (P : WeakFiniteJetPackage s A B)
    (C : CompleteSpace X) (hp : P = @weakFiniteJetPackage _ _ _ _ _ _ _ C s A B)
    (u : P.carrier) (i : Fin s) (p : I) :
    A p (u.val i.succ) = B p (u.val i.castSucc) := by
  subst P
  exact (mem_weakFiniteJetGraph_iff s A B u.val).mp u.prop i p

/-- The intrinsic weak derivative identities of the energy jet at each center,
in the physical Bochner coordinates including a degenerate initial interval. -/
theorem cirWeakEnergyJet_localWeakTests (s : ℕ) (u : Y[s]) (j : ℤ) (i : Fin s)
    (φ : cirInteriorTests) :
    (cirPriceValueTest ν₀ hr (j : ℝ) heavy φ).compLpL 2 τ (Z[s,j,u] i.succ) =
      (cirPriceWeakDerivativeTest ν₀ hr (j : ℝ) heavy φ).compLpL 2 τ (Z[s,j,u] i.castSucc) := by
  have h := @readLocalTests _ _ _ (_) (_) (_) (_) s _ _ (localPriceJet hν hr hT heavy s)
  exact h (completeSpace_cirUniformTimeEnergyFamily ν₀ hr hT heavy) rfl u i (j,φ)

/-- Canonical price derivative jet of the square-root fibre at a prescribed localization center. -/
noncomputable def cirWeakEnergyJetSquareRootFibre (s : ℕ) (u : Y[s]) (j : ℤ) :
    Fin (s+2) → Lp W[j] 2 τ :=
  cirSquareRootFibreBochnerJet τ hν hr (j : ℝ) heavy s Z[s,j,u]

local notation "J" => cirWeakEnergyJetSquareRootFibre hν hr hT heavy

/-- All orders, centers, fibre directions and compact price tests hold simultaneously
on a single full-measure set of dates. -/
theorem cirWeakEnergyJetSquareRootFibre_weakTests (s : ℕ) (u : Y[s]) :
    ∀ᵐ t ∂τ, ∀ (j : ℤ) (k : Fin (s+1)) (a : H) (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, ⟪a,J s u j k.succ t x⟫_ℝ*φ x) =
        -(∫ x, ⟪a,J s u j k.castSucc t x⟫_ℝ*deriv φ x) :=
  ae_all_iff.2 fun j => cirSquareRootFibreBochnerJet_weakTests τ hν hr (j : ℝ) heavy s
    Z[s,j,u] (cirWeakEnergyJet_localWeakTests hν hr hT heavy s u j)

/-- The order s+1 coordinate agrees with the rescaled horizontal component
of the order s state, and the same identity holds for every preceding pair. -/
theorem cirWeakEnergyJetSquareRootFibre_ae (s : ℕ) (u : Y[s]) :
    ∀ᵐ t ∂τ, ∀ (j : ℤ) (k : Fin (s+1)),
      let S := cirProductPivotSections hν hr (j : ℝ) heavy
      let v := Z[s,j,u] k t
      J s u j k.castSucc t = S (cirClosedEnergyGraph_hardyMul hν hr (j : ℝ) heavy false v) ∧
      J s u j k.succ t = S (Real.sqrt (ν/rate) •
        cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate (j : ℝ) heavy) 1 v) :=
  ae_all_iff.2 fun j => cirSquareRootFibreBochnerJet_ae τ hν hr (j : ℝ) heavy s
    Z[s,j,u] (cirWeakEnergyJet_localWeakTests hν hr hT heavy s u j)

end DufetelleMath.MathematicalFinance
