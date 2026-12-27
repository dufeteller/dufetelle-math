/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryBochnerPhysicalBudget
import DufetelleMath.MathematicalFinance.CIRPhysicalPairedSolveBudget
import DufetelleMath.MathematicalFinance.CIRMatchedPhysicalPairedSolveMap

/-! Norm and compatibility of the actual paired solve along a stationary price path. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirStationaryMatchedGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirStationaryMatchedGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Θ" => Icc (0 : ℝ) T
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "V[" b "]" => (cirClosedEnergyGraph ν rate μ[b] : Type)
local notation "J[" b "]" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ[b] 0)
local notation "G[" b "]" => (zeroTraceTimeGraph (μ := τ) J[b] 0 : Type)
local notation "W[" b "]" => (Lp (Lp ℝ ⊤ μ[b]) ⊤ τ : Type)
local notation "H[" b "]" => (Lp ℝ 2 μ[b] : Type)
local notation "F[" b "]" => (Lp (H[b] × H[b]) 2 τ : Type)
local notation "Y[" b "]" => (Lp (V[b] →L[ℝ] ℝ) 2 τ : Type)

/-- Along a common price path the two stationary weak solves agree in
the light Bochner energy space. The common coefficient envelope and the
two diagonal inverse budgets control this same bounded linear map. -/
theorem cirStationaryPhysicalPairedSolve_compatible_and_bounded (hT : 0 ≤ T)
    (a D c L q : C(Θ,B₀)) (M : ℝ≥0) (hM : 1 ≤ M)
    (ha : ‖a‖ ≤ M) (hD : ‖D‖ ≤ M) (hc : ‖c‖ ≤ M) (hL : ‖L‖ ≤ M)
    (E₀ : G[false] ≃L[ℝ] Y[false]) (E₁ : G[true] ≃L[ℝ] Y[true])
    {B₁ B₂ : ℝ} (h₁ : ‖E₀.symm.toContinuousLinearMap‖ ≤ B₁)
    (h₂ : ‖E₁.symm.toContinuousLinearMap‖ ≤ B₂) :
    let p₀ := cirLightBochnerPriceCoefficient hν hr j hT
    let p₁ := cirBochnerPriceCoefficientWeight hν hr j true hT
    let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j true hT
    let hμ : μ[false] ≤ (1 : ℝ≥0∞) • μ[true] := by
      rw [cirLightEnergyMeasure_eq_prod,one_smul]; exact cirLightMeasure_le hν hr j true
    let Q := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ
    let S := cirPhysicalPairedSolveMap hν hr j (p₀ L) (p₁ a) (p₁ D) (p₁ c) (p₁ L) σ E₀ E₁
    let P := 2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*M
    let C := P*cirRankOneFluxCoefficientBudget ν rate*M*(1+Real.sqrt (1+ν/(ν-1)))
    E₀.toContinuousLinearMap = cirFullLightEvolution hν hr ξ j (p₀ a) (p₀ D) (p₀ c) (p₀ L) (p₀ q) →
    E₁.toContinuousLinearMap = zeroTraceEvolutionOfClass J[true] (cirBochnerTranslatedSpatialForm hν hr ξ j
      true false (p₁ a) (p₁ D) (p₁ c) (p₁ L) σ (p₁ q) 0) →
    Function.Injective (zeroTraceEvolutionOfClass J[false] (cirBochnerTranslatedSpatialForm hν hr ξ j
      false false (p₀ a) (p₀ D) (p₀ c) (p₀ L) 0 (p₀ q) 0)) →
    ‖S‖ ≤ max (B₁*P) (B₂*(P+C*B₁*P)) ∧ ∀ f : F[true], Q.compLpL 2 τ (S f).2.val.1 = (S f).1.val.1 := by
  intro p₀ p₁ σ hμ Q S P C hE₀ hE₁ hInj
  have hP₀ : ‖p₀ L‖ ≤ M := (norm_cirLightBochnerPriceCoefficient_le hν hr j hT L).trans hL
  have hP₁ (u : C(Θ,B₀)) (hu : ‖u‖ ≤ M) : ‖p₁ u‖ ≤ M :=
    (norm_cirBochnerPriceCoefficientWeight_le hν hr j true hT u).trans hu
  have hσ : ‖σ‖ ≤ M := (norm_cirStationaryVerticalBochnerTestScore_le (rate := rate) hν j hT true).trans
    (show (1 : ℝ) ≤ (M : ℝ) from hM)
  refine ⟨norm_cirPhysicalPairedSolveMap_le hν hr j (p₀ L) (p₁ a) (p₁ D) (p₁ c) (p₁ L) σ
    E₀ E₁ M hP₀ (hP₁ L hL) hσ (hP₁ a ha) (hP₁ D hD) (hP₁ c hc) h₁ h₂, ?_⟩
  have hAgree (u : C(Θ,B₀)) : ∀ᵐ t ∂τ, (p₁ u) t =ᵐ[μ[false]] (p₀ u) t :=
    cirBochnerPriceCoefficientWeight_agrees hν hr j hT u
  have hσRep : ∀ᵐ t ∂τ, σ t =ᵐ[μ[true]] fun z => (1+z.2)⁻¹ := by
    simpa only [ite_true] using cirStationaryVerticalBochnerTestScore_ae (rate := rate) hν j true hT
  have hCoef : ∀ᵐ t ∂τ, (p₁ a t =ᵐ[μ[false]] p₀ a t) ∧ (p₁ D t =ᵐ[μ[false]] p₀ D t) ∧
      (p₁ c t =ᵐ[μ[false]] p₀ c t) ∧ (p₁ L t =ᵐ[μ[false]] p₀ L t) ∧
      (p₁ q t =ᵐ[μ[false]] p₀ q t) ∧ (σ t =ᵐ[μ[true]] fun z => (1+z.2)⁻¹) := by
    filter_upwards [hAgree a,hAgree D,hAgree c,hAgree L,hAgree q,hσRep] with t ha hD hc hL hq hσ
    exact ⟨ha,hD,hc,hL,hq,hσ⟩
  intro f
  exact cirPhysicalPairedSolveMap_restrictHeavy hν hr ξ j (p₀ a) (p₀ D) (p₀ c) (p₀ L) (p₀ q)
    (p₁ a) (p₁ D) (p₁ c) (p₁ L) σ (p₁ q) f E₀ E₁ hE₀ hE₁ hInj hCoef

end DufetelleMath.MathematicalFinance
