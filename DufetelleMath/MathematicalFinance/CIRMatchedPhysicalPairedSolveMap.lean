/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyEvolutionFromFullLightMatched
import DufetelleMath.MathematicalFinance.CIRPhysicalPairedSolveMap

/-! Lift a complete light CIR solution, including its nonzero scalar marginal, to the heavy weight. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirMatchedPhysicalPairedSolveGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirMatchedPhysicalPairedSolveGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

/-- The actual bounded linear paired solve selects solutions that agree in
the common Bochner energy state, whenever the physical coefficient classes match. -/
theorem cirPhysicalPairedSolveMap_restrictHeavy
    (a₀ b₀ c₀ L₀ q₀ : W[false]) (a₁ b₁ c₁ L₁ σ₁ q₁ : W[true]) (f : F[true])
    (E₀ : G[false] ≃L[ℝ] Yt[false]) (E₁ : G[true] ≃L[ℝ] Yt[true]) :
    let A₀ := cirFullLinearizedBochnerSpatialForm hν hr ξ j a₀ b₀ c₀ L₀ q₀
    let B₀ := cirBochnerTranslatedSpatialForm hν hr ξ j false false a₀ b₀ c₀ L₀ 0 q₀ 0
    let B₁ := cirBochnerTranslatedSpatialForm hν hr ξ j true false a₁ b₁ c₁ L₁ σ₁ q₁ 0
    let hμ : μ[false] ≤ (1 : ℝ≥0∞) • μ[true] := by
      rw [cirLightEnergyMeasure_eq_prod,one_smul]; exact cirLightMeasure_le hν hr j true
    let Q := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ
    let g := cirPhysicalPairedSolveMap hν hr j L₀ a₁ b₁ c₁ L₁ σ₁ E₀ E₁ f
    E₀.toContinuousLinearMap = zeroTraceEvolutionOfClass J[false] A₀ →
    E₁.toContinuousLinearMap = zeroTraceEvolutionOfClass J[true] B₁ →
    Function.Injective (zeroTraceEvolutionOfClass J[false] B₀) →
    (∀ᵐ t ∂τ, (a₁ t =ᵐ[μ[false]] a₀ t) ∧ (b₁ t =ᵐ[μ[false]] b₀ t) ∧
      (c₁ t =ᵐ[μ[false]] c₀ t) ∧ (L₁ t =ᵐ[μ[false]] L₀ t) ∧ (q₁ t =ᵐ[μ[false]] q₀ t) ∧
      (σ₁ t =ᵐ[μ[true]] fun z => (1+z.2)⁻¹)) →
    Q.compLpL 2 τ g.2.val.1 = g.1.val.1 := by
  intro A₀ B₀ B₁ hμ Q g hE₀ hE₁ hInj hCoef
  let F₀ := cirBochnerTranslatedFluxLoad hν hr j false L₀ 0 (cirBochnerFluxData_restrictHeavy hν hr j f) 0
  let F₁ := cirBochnerTranslatedFluxLoad hν hr j true L₁ σ₁ f 0
  let u := E₀.symm F₀
  let R₁ := cirFullHeavyProjectedBochnerLoad hν hr j a₁ b₁ c₁ L₁ σ₁ u.val.1
  let v := E₁.symm (F₁+R₁)
  have hu : zeroTraceEvolutionOfClass J[false] A₀ u = F₀ :=
    (DFunLike.congr_fun hE₀.symm u).trans (E₀.apply_symm_apply F₀)
  have h := exists_cirHeavyEvolution_from_matchedFullLight hν hr ξ j a₀ b₀ c₀ L₀ q₀ a₁ b₁ c₁ L₁ σ₁ q₁
    f u E₁ hu hE₁ hInj hCoef
  have hv : zeroTraceEvolutionOfClass J[true] B₁ v = F₁+R₁ :=
    (DFunLike.congr_fun hE₁.symm v).trans (E₁.apply_symm_apply (F₁+R₁))
  have hV : h.choose = v := E₁.injective
    ((DFunLike.congr_fun hE₁ h.choose).trans (h.choose_spec.1.trans (hv.symm.trans (DFunLike.congr_fun hE₁.symm v))))
  have hPair : g = (u,v) := cirPhysicalPairedSolveMap_apply hν hr j L₀ a₁ b₁ c₁ L₁ σ₁ E₀ E₁ f
  have hAgree : Q.compLpL 2 τ v.val.1 = u.val.1 :=
    (congrArg (fun x : G[true] => Q.compLpL 2 τ x.val.1) hV).symm.trans h.choose_spec.2.1
  exact (congrArg (fun x : G[false] × G[true] => Q.compLpL 2 τ x.2.val.1) hPair).trans
    (hAgree.trans (congrArg (fun x : G[false] × G[true] => x.1.val.1) hPair).symm)

end DufetelleMath.MathematicalFinance
