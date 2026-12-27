/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyLocalRestriction

/-! Restriction of a matched CIR Bochner local evolution over divided tests. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirKnownLightMatchGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirKnownLightMatchGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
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

/-- The heavy local inverse restricts to the prescribed light local solution
when the two tested equations agree and the light equation is injective. -/
theorem cirHeavyLocalInverse_matches_light (B₀ : A[false]) (B₁ : A[true])
    (F₀ : Yt[false]) (F₁ : Yt[true]) (g₀ : G[false]) (E₁ : G[true] ≃L[ℝ] Yt[true]) :
    let hμ : μ[false] ≤ (1 : ℝ≥0∞) • μ[true] := by
      rw [cirLightEnergyMeasure_eq_prod,one_smul]; exact cirLightMeasure_le hν hr j true
    let Q := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ
    zeroTraceEvolutionOfClass J[false] B₀ g₀ = F₀ →
    E₁.toContinuousLinearMap = zeroTraceEvolutionOfClass J[true] B₁ →
    Function.Injective (zeroTraceEvolutionOfClass J[false] B₀) →
    (∀ v : cirInteriorTests, ∀ᵐ t ∂τ, ∀ u : V[true], B₀ t (Q u) (test₀ v) = B₁ t u (test₁ v)) →
    (∀ v : cirInteriorTests, ∀ᵐ t ∂τ, F₀ t (test₀ v) = F₁ t (test₁ v)) →
    ∃ g₁ : G[true], zeroTraceEvolutionOfClass J[true] B₁ g₁ = F₁ ∧
      Q.compLpL 2 τ g₁.val.1 = g₀.val.1 ∧ ‖g₁‖ ≤ ‖E₁.symm.toContinuousLinearMap‖*‖F₁‖ := by
  intro hμ Q hG₀ hE hInj hForm hLoad
  let g₁ := E₁.symm F₁
  have hG₁ : zeroTraceEvolutionOfClass J[true] B₁ g₁ = F₁ :=
    (DFunLike.congr_fun hE.symm g₁).trans (E₁.apply_symm_apply F₁)
  have h := exists_cirLocalBochnerEvolution_restrictHeavy hν hr j B₀ B₁ F₀ F₁ g₁ hG₁ hForm hLoad
  have he : h.choose = g₀ := hInj (h.choose_spec.1.trans hG₀.symm)
  have hs : Q.compLpL 2 τ g₁.val.1 = g₀.val.1 :=
    h.choose_spec.2.symm.trans (congrArg (fun u : G[false] => u.val.1) he)
  exact ⟨g₁,hG₁,hs,E₁.symm.toContinuousLinearMap.le_opNorm F₁⟩

end DufetelleMath.MathematicalFinance
