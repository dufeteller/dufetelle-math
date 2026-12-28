/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullProjectedBochnerRankAgreement
import DufetelleMath.MathematicalFinance.CIRBochnerLoadWeightAgreement
import Foundations.Analysis.EvolutionMatchedHeavyClass

/-! Joint compatibility of the physical load and projected rank perturbation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirJointWeightLoadGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirJointWeightLoadGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

/-- The normalized source and the rank correction have matching total
loads on the original light test and its divided heavy lift. -/
theorem cirFullPhysicalLoadPair_weight_agreement
    (a₀ b₀ c₀ L₀ q₀ : W[false]) (a₁ b₁ c₁ L₁ σ₁ : W[true]) (f₁ : F[true]) (u : U[false])
    (hCoef : ∀ᵐ t ∂τ, (a₁ t =ᵐ[μ[false]] a₀ t) ∧ (b₁ t =ᵐ[μ[false]] b₀ t) ∧
      (c₁ t =ᵐ[μ[false]] c₀ t) ∧ (L₁ t =ᵐ[μ[false]] L₀ t))
    (hσ : ∀ᵐ t ∂τ, σ₁ t =ᵐ[μ[true]] fun z => (1+z.2)⁻¹) (v : cirInteriorTests) :
    let v₀ := cirInteriorTestOnGraph ν rate μ[false] v
    let v₁ := cirInteriorTestOnGraph ν rate μ[true] (cirHeavyDividedInteriorTest v)
    let f₀ := cirBochnerFluxData_restrictHeavy hν hr j f₁
    let F₀ := cirBochnerTranslatedFluxLoad hν hr j false L₀ 0 f₀ 0
    let F₁ := cirBochnerTranslatedFluxLoad hν hr j true L₁ σ₁ f₁ 0
    let R₀ := cirFullLightProjectedBochnerRank hν hr j ξ a₀ b₀ c₀ L₀ q₀
    let M := lpTopOperatorFamily (X := V[false]) («Y» := Y[false]) τ 2
    let r₀ := (M R₀) u
    let R₁ := cirFullHeavyProjectedBochnerLoad hν hr j a₁ b₁ c₁ L₁ σ₁ u
    ∀ᵐ t ∂τ, (F₀+r₀) t v₀ = (F₁+R₁) t v₁ := by
  intro v₀ v₁ f₀ F₀ F₁ R₀ M r₀ R₁
  have hL : ∀ᵐ t ∂τ, L₁ t =ᵐ[μ[false]] L₀ t := hCoef.mono fun _ h => h.2.2.2
  have hp : ∀ᵐ t ∂τ, r₀ t v₀ = R₁ t v₁ :=
    cirFullProjectedBochnerRank_weight_agreement hν hr ξ j a₀ b₀ c₀ L₀ q₀ a₁ b₁ c₁ L₁ σ₁ u hCoef v
  have hf : ∀ᵐ t ∂τ, F₀ t v₀ = F₁ t v₁ :=
    cirBochnerFluxLoad_weight_agreement hν hr j L₀ L₁ σ₁ f₁ hL hσ v
  exact add_matchedEvolutionLoads v₀ v₁ F₀ r₀ F₁ R₁ hf hp

end DufetelleMath.MathematicalFinance
