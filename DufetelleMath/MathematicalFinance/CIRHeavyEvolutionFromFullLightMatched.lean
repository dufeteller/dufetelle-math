/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCombinedPhysicalLoadAgreement
import DufetelleMath.MathematicalFinance.CIRFullLightLocalEquation
import DufetelleMath.MathematicalFinance.CIRLocalBochnerFormWeightAgreement
import DufetelleMath.MathematicalFinance.CIRFullProjectedBochnerRankAgreement
import DufetelleMath.MathematicalFinance.CIRFullProjectedBochnerRank
import DufetelleMath.MathematicalFinance.CIRHeavyLocalMatchesKnownLight
import DufetelleMath.MathematicalFinance.CIRBochnerLoadWeightAgreement
import DufetelleMath.MathematicalFinance.CIRLightEvolutionDiagonal
import DufetelleMath.MathematicalFinance.CIRHeavyLightLocalEvolution

/-! Lift a complete light CIR solution, including its nonzero scalar marginal, to the heavy weight. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirHeavyMatchedFullSolveGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirHeavyMatchedFullSolveGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

/-- The heavy local solve of a full light solution uses the common
physical flux and a projected rank correction. Its restriction recovers
the entire light state, including the scalar marginal. -/
theorem exists_cirHeavyEvolution_from_matchedFullLight
    (a₀ b₀ c₀ L₀ q₀ : W[false]) (a₁ b₁ c₁ L₁ σ₁ q₁ : W[true]) (f₁ : F[true])
    (g₀ : G[false]) (E₁ : G[true] ≃L[ℝ] Yt[true]) :
    let A₀ := cirFullLinearizedBochnerSpatialForm hν hr ξ j a₀ b₀ c₀ L₀ q₀
    let B₀ := cirBochnerTranslatedSpatialForm hν hr ξ j false false a₀ b₀ c₀ L₀ 0 q₀ 0
    let B₁ := cirBochnerTranslatedSpatialForm hν hr ξ j true false a₁ b₁ c₁ L₁ σ₁ q₁ 0
    let f₀ := cirBochnerFluxData_restrictHeavy hν hr j f₁
    let F₀ := cirBochnerTranslatedFluxLoad hν hr j false L₀ 0 f₀ 0
    let F₁ := cirBochnerTranslatedFluxLoad hν hr j true L₁ σ₁ f₁ 0
    let R₁ := cirFullHeavyProjectedBochnerLoad hν hr j a₁ b₁ c₁ L₁ σ₁ g₀.val.1
    let hμ : μ[false] ≤ (1 : ℝ≥0∞) • μ[true] := by
      rw [cirLightEnergyMeasure_eq_prod,one_smul]; exact cirLightMeasure_le hν hr j true
    let Q := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ
    zeroTraceEvolutionOfClass J[false] A₀ g₀ = F₀ →
    E₁.toContinuousLinearMap = zeroTraceEvolutionOfClass J[true] B₁ →
    Function.Injective (zeroTraceEvolutionOfClass J[false] B₀) →
    (∀ᵐ t ∂τ, (a₁ t =ᵐ[μ[false]] a₀ t) ∧ (b₁ t =ᵐ[μ[false]] b₀ t) ∧
      (c₁ t =ᵐ[μ[false]] c₀ t) ∧ (L₁ t =ᵐ[μ[false]] L₀ t) ∧ (q₁ t =ᵐ[μ[false]] q₀ t) ∧
      (σ₁ t =ᵐ[μ[true]] fun z => (1+z.2)⁻¹)) →
    ∃ g₁ : G[true], zeroTraceEvolutionOfClass J[true] B₁ g₁ = F₁+R₁ ∧
      Q.compLpL 2 τ g₁.val.1 = g₀.val.1 ∧ ‖g₁‖ ≤ ‖E₁.symm.toContinuousLinearMap‖*‖F₁+R₁‖ := by
  intro A₀ B₀ B₁ f₀ F₀ F₁ R₁ hμ Q hg₀ hE₁ hInj hCoef
  let R₀ := cirFullLightProjectedBochnerRank hν hr j ξ a₀ b₀ c₀ L₀ q₀
  let M := lpTopOperatorFamily (X := V[false]) («Y» := Y[false]) τ 2
  let r₀ := (M R₀) g₀.val.1
  have hLocal₀ : zeroTraceEvolutionOfClass J[false] B₀ g₀ = F₀+r₀ :=
    (cirFullLightEvolution_eq_local_add_projectedRank hν hr ξ j a₀ b₀ c₀ L₀ q₀ g₀).trans
      (congrArg (fun x : Yt[false] => x+r₀) hg₀)
  have hForm (v : cirInteriorTests) : ∀ᵐ t ∂τ, ∀ u : V[true],
      B₀ t (Q u) (cirInteriorTestOnGraph ν rate μ[false] v) =
        B₁ t u (cirInteriorTestOnGraph ν rate μ[true] (cirHeavyDividedInteriorTest v)) :=
    cirLocalBochnerForm_weight_agreement hν hr ξ j a₀ b₀ c₀ L₀ q₀ a₁ b₁ c₁ L₁ σ₁ q₁ v hCoef
  have hh : ∀ᵐ t ∂τ, (a₁ t =ᵐ[μ[false]] a₀ t) ∧ (b₁ t =ᵐ[μ[false]] b₀ t) ∧
      (c₁ t =ᵐ[μ[false]] c₀ t) ∧ (L₁ t =ᵐ[μ[false]] L₀ t) :=
    hCoef.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
  have hσ : ∀ᵐ t ∂τ, σ₁ t =ᵐ[μ[true]] fun z => (1+z.2)⁻¹ := hCoef.mono fun _ h => h.2.2.2.2.2
  have hLoad (v : cirInteriorTests) : ∀ᵐ t ∂τ,
      (F₀+r₀) t (cirInteriorTestOnGraph ν rate μ[false] v) =
        (F₁+R₁) t (cirInteriorTestOnGraph ν rate μ[true] (cirHeavyDividedInteriorTest v)) :=
    cirFullPhysicalLoadPair_weight_agreement hν hr ξ j a₀ b₀ c₀ L₀ q₀ a₁ b₁ c₁ L₁ σ₁ f₁ g₀.val.1 hh hσ v
  exact cirHeavyLocalInverse_matches_light hν hr j B₀ B₁ (F₀+r₀) (F₁+R₁) g₀ E₁
    hLocal₀ hE₁ hInj hForm hLoad

end DufetelleMath.MathematicalFinance
