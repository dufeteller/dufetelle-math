/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyEvolutionFromFullLightMatched
import DufetelleMath.MathematicalFinance.CIRPhysicalPriceCoefficientWeights
import DufetelleMath.MathematicalFinance.CIRStationaryVerticalScoreClass

/-! Compatible light and heavy stationary CIR solves on a common scalar price path. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirStationaryCoupledPathGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirStationaryCoupledPathGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "Θ" => Icc (0 : ℝ) T
local notation "Q" => cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top (by
  rw [cirLightEnergyMeasure_eq_prod,one_smul]; exact cirLightMeasure_le hν hr j true)

/-- On the same compact physical price path, the complete light and
local heavy solves agree after restriction to the light measure. Both
physical charges include the original-gamma projected rank contribution
where it belongs. -/
theorem exists_cirStationaryCoupledPathSolve (hT : 0 ≤ T) (a D c L q : C(Θ,Lp ℝ ⊤ w)) (f : F[true])
    (E₀ : G[false] ≃L[ℝ] Yt[false]) (E₁ : G[true] ≃L[ℝ] Yt[true]) :
    let l := cirLightBochnerPriceCoefficient hν hr j hT
    let m := cirBochnerPriceCoefficientWeight hν hr j true hT
    let σ := cirStationaryVerticalBochnerTestScore hν (rate := rate) j true hT
    let A₀ := cirFullLightEvolution hν hr ξ j (l a) (l D) (l c) (l L) (l q)
    let B₀ := cirBochnerTranslatedSpatialForm hν hr ξ j false false (l a) (l D) (l c) (l L) 0 (l q) 0
    let B₁ := cirBochnerTranslatedSpatialForm hν hr ξ j true false (m a) (m D) (m c) (m L) σ (m q) 0
    let f₀ := cirBochnerFluxData_restrictHeavy hν hr j f
    let F₀ := cirBochnerTranslatedFluxLoad hν hr j false (l L) 0 f₀ 0
    let F₁ := cirBochnerTranslatedFluxLoad hν hr j true (m L) σ f 0
    E₀.toContinuousLinearMap = A₀ → E₁.toContinuousLinearMap = zeroTraceEvolutionOfClass J[true] B₁ →
    Function.Injective (zeroTraceEvolutionOfClass J[false] B₀) →
    ∃ (g₀ : G[false]) (g₁ : G[true]), A₀ g₀ = F₀ ∧
      zeroTraceEvolutionOfClass J[true] B₁ g₁ = F₁+cirFullHeavyProjectedBochnerLoad hν hr j (m a) (m D) (m c) (m L) σ g₀.val.1 ∧
      (Q).compLpL 2 τ g₁.val.1 = g₀.val.1 ∧
      ‖g₀‖ ≤ ‖E₀.symm.toContinuousLinearMap‖*‖F₀‖ ∧
      ‖g₁‖ ≤ ‖E₁.symm.toContinuousLinearMap‖*‖F₁+cirFullHeavyProjectedBochnerLoad hν hr j (m a) (m D) (m c) (m L) σ g₀.val.1‖ := by
  intro l m σ A₀ B₀ B₁ f₀ F₀ F₁ hE₀ hE₁ hInj
  let g₀ := E₀.symm F₀
  have hg₀ : A₀ g₀ = F₀ := (DFunLike.congr_fun hE₀.symm g₀).trans (E₀.apply_symm_apply F₀)
  have hσ : ∀ᵐ t ∂τ, σ t =ᵐ[μ[true]] fun z => (1+z.2)⁻¹ := by
    simpa only [ite_true] using cirStationaryVerticalBochnerTestScore_ae hν (rate := rate) j true hT
  have hCoef : ∀ᵐ t ∂τ, (m a t =ᵐ[μ[false]] l a t) ∧ (m D t =ᵐ[μ[false]] l D t) ∧
      (m c t =ᵐ[μ[false]] l c t) ∧ (m L t =ᵐ[μ[false]] l L t) ∧ (m q t =ᵐ[μ[false]] l q t) ∧
      (σ t =ᵐ[μ[true]] fun z => (1+z.2)⁻¹) := by
    filter_upwards [cirBochnerPriceCoefficientWeight_agrees hν hr j hT a,
      cirBochnerPriceCoefficientWeight_agrees hν hr j hT D,cirBochnerPriceCoefficientWeight_agrees hν hr j hT c,
      cirBochnerPriceCoefficientWeight_agrees hν hr j hT L,cirBochnerPriceCoefficientWeight_agrees hν hr j hT q,hσ]
      with t ha hD hc hL hq hs
    exact ⟨ha,hD,hc,hL,hq,hs⟩
  have h := exists_cirHeavyEvolution_from_matchedFullLight hν hr ξ j
    (l a) (l D) (l c) (l L) (l q) (m a) (m D) (m c) (m L) σ (m q) f g₀ E₁ hg₀ hE₁ hInj hCoef
  let g₁ := h.choose
  have hg₁ := h.choose_spec.1
  have hagree := h.choose_spec.2.1
  have hbudget := h.choose_spec.2.2
  exact ⟨g₀,g₁,hg₀,hg₁,hagree,E₀.symm.toContinuousLinearMap.le_opNorm F₀,hbudget⟩

end DufetelleMath.MathematicalFinance
