/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.EvolutionDenseClassTransfer
import DufetelleMath.MathematicalFinance.CIRHeavyLightEvolutionTests

/-! Restriction of a matched CIR Bochner local evolution over divided tests. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirHeavyLocalRestrictionGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirHeavyLocalRestrictionGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate μ[b] : Type)
local notation "Y[" b "]" => (V[b] →L[ℝ] ℝ)
local notation "B[" b "]" => (Lp ℝ ⊤ μ[b] : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "W[" b "]" => (Lp B[b] ⊤ τ : Type)
local notation "S[" b "]" => cirClosedEnergyGraph_component ν rate μ[b] 0
local notation "J[" b "]" => hilbertPivotMass S[b]
local notation "G[" b "]" => (zeroTraceTimeGraph (μ := τ) J[b] 0 : Type)
local notation "Yt[" b "]" => (Lp Y[b] 2 τ : Type)
local notation "U[" b "]" => (Lp V[b] 2 τ : Type)
local notation "H[" b "]" => (Lp ℝ 2 μ[b] : Type)
local notation "F[" b "]" => (Lp (H[b] × H[b]) 2 τ : Type)

local notation "A[" b "]" => (Lp (V[b] →L[ℝ] Y[b]) ⊤ τ : Type)
local notation "test₀" => cirInteriorTestOnGraph ν rate μ[false]
local notation "test₁" => fun v => cirInteriorTestOnGraph ν rate μ[true] (cirHeavyDividedInteriorTest v)

/-- A heavy local physical solution restricts to the light equation
when the two bounded classes and loads agree on the divided tests. -/
theorem exists_cirLocalBochnerEvolution_restrictHeavy (B₀ : A[false]) (B₁ : A[true])
    (F₀ : Yt[false]) (F₁ : Yt[true]) (g₁ : G[true]) :
    let hμ : μ[false] ≤ (1 : ℝ≥0∞) • μ[true] := by
      rw [cirLightEnergyMeasure_eq_prod,one_smul]; exact cirLightMeasure_le hν hr j true
    let Q := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ
    zeroTraceEvolutionOfClass J[true] B₁ g₁ = F₁ →
    (∀ v : cirInteriorTests, ∀ᵐ t ∂τ, ∀ u : V[true], B₀ t (Q u) (test₀ v) = B₁ t u (test₁ v)) →
    (∀ v : cirInteriorTests, ∀ᵐ t ∂τ, F₀ t (test₀ v) = F₁ t (test₁ v)) →
    ∃ g₀ : G[false], zeroTraceEvolutionOfClass J[false] B₀ g₀ = F₀ ∧ g₀.val.1 = Q.compLpL 2 τ g₁.val.1 := by
  intro hμ Q hg₁ hForm hLoad
  let a₀ : ℝ → V[false] →L[ℝ] Y[false] := fun t => B₀ t
  let a₁ : ℝ → V[true] →L[ℝ] Y[true] := fun t => B₁ t
  have hA₀ : AEStronglyMeasurable a₀ τ := Lp.aestronglyMeasurable B₀
  have hA₁ : AEStronglyMeasurable a₁ τ := Lp.aestronglyMeasurable B₁
  have hC₀ : ∀ᵐ t ∂τ, ‖a₀ t‖ ≤ ‖B₀‖₊ := ae_norm_le_boundedBochnerClass B₀
  have hC₁ : ∀ᵐ t ∂τ, ‖a₁ t‖ ≤ ‖B₁‖₊ := ae_norm_le_boundedBochnerClass B₁
  have e₀ := zeroTraceEvolutionOfClass_eq J[false] B₀ a₀ hA₀ ‖B₀‖₊ hC₀ (EventuallyEq.refl _ _)
  have e₁ := zeroTraceEvolutionOfClass_eq J[true] B₁ a₁ hA₁ ‖B₁‖₊ hC₁ (EventuallyEq.refl _ _)
  have hG₁ : zeroTraceEvolutionOperator J[true] a₁ hA₁ ‖B₁‖₊ hC₁ g₁ = F₁ :=
    (DFunLike.congr_fun e₁.symm g₁).trans hg₁
  let h := exists_cirEvolution_restrict_heavy_of_spatial_tests hν hr j a₀ a₁ hA₀ hA₁
    ‖B₀‖₊ ‖B₁‖₊ hC₀ hC₁ g₁ F₀ F₁ hG₁ hForm hLoad
  exact ⟨h.choose,(DFunLike.congr_fun e₀ h.choose).trans h.choose_spec.1,h.choose_spec.2⟩

end DufetelleMath.MathematicalFinance
