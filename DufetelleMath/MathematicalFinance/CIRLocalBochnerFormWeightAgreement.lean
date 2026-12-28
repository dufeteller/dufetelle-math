/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFullProjectedBochnerRank
import DufetelleMath.MathematicalFinance.CIRBochnerLoadWeightAgreement
import DufetelleMath.MathematicalFinance.CIRLightEvolutionDiagonal
import DufetelleMath.MathematicalFinance.CIRHeavyLightLocalEvolution

/-! Lift a complete light CIR solution, including its nonzero scalar marginal, to the heavy weight. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirBochnerLocalWeightGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirBochnerLocalWeightGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

/-- The heavy and light local Bochner forms coincide on physically matching divided tests. -/
theorem cirLocalBochnerForm_weight_agreement
    (a₀ b₀ c₀ L₀ q₀ : W[false]) (a₁ b₁ c₁ L₁ σ₁ q₁ : W[true])
    (v : cirInteriorTests) :
    let B₀ := cirBochnerTranslatedSpatialForm hν hr ξ j false false a₀ b₀ c₀ L₀ 0 q₀ 0
    let B₁ := cirBochnerTranslatedSpatialForm hν hr ξ j true false a₁ b₁ c₁ L₁ σ₁ q₁ 0
    let hμ : μ[false] ≤ (1 : ℝ≥0∞) • μ[true] := by
      rw [cirLightEnergyMeasure_eq_prod,one_smul]; exact cirLightMeasure_le hν hr j true
    let Q := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ
    (∀ᵐ t ∂τ, (a₁ t =ᵐ[μ[false]] a₀ t) ∧ (b₁ t =ᵐ[μ[false]] b₀ t) ∧
      (c₁ t =ᵐ[μ[false]] c₀ t) ∧ (L₁ t =ᵐ[μ[false]] L₀ t) ∧ (q₁ t =ᵐ[μ[false]] q₀ t) ∧
      (σ₁ t =ᵐ[μ[true]] fun z => (1+z.2)⁻¹)) →
    ∀ᵐ t ∂τ, ∀ u : V[true], B₀ t (Q u) (cirInteriorTestOnGraph ν rate μ[false] v) =
      B₁ t u (cirInteriorTestOnGraph ν rate μ[true] (cirHeavyDividedInteriorTest v)) := by
  intro B₀ B₁ hμ Q hCoef
  filter_upwards [hCoef,cirBochnerTranslatedSpatialForm_ae hν hr ξ j false false a₀ b₀ c₀ L₀ 0 q₀ 0,
    cirBochnerTranslatedSpatialForm_ae hν hr ξ j true false a₁ b₁ c₁ L₁ σ₁ q₁ 0,Lp.coeFn_zero B[false] ⊤ τ]
    with t ht ht₀ ht₁ hZero
  obtain ⟨ha,hb,hc,hL,hq,hσ⟩ := ht
  have e₀ : B₀ t = cirLocalSpatialForm hν hr ξ j false (a₀ t) (b₀ t) (c₀ t) (L₀ t) 0 (q₀ t) := by
    simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,Bool.false_eq_true,ite_false,
      show (0 : W[false]) t = 0 from hZero] using ht₀
  have e₁ : B₁ t = cirLocalSpatialForm hν hr ξ j true (a₁ t) (b₁ t) (c₁ t) (L₁ t) (σ₁ t) (q₁ t) := by
    simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,Bool.false_eq_true,ite_false] using ht₁
  intro u
  let v₀ := cirInteriorTestOnGraph ν rate μ[false] v
  let v₁ := cirInteriorTestOnGraph ν rate μ[true] (cirHeavyDividedInteriorTest v)
  change B₀ t (Q u) v₀ = B₁ t u v₁
  refine (congrArg (fun A : V[false] →L[ℝ] Y[false] => A (Q u) v₀) e₀).trans ?_
  refine Eq.trans ?_ ((congrArg (fun A : V[true] →L[ℝ] Y[true] => A u v₁) e₁).symm)
  exact (cirLocalSpatialForm_heavy_light_pairing hν hr ξ j (a₁ t) (b₁ t) (c₁ t) (L₁ t) (σ₁ t) (q₁ t)
    (a₀ t) (b₀ t) (c₀ t) (L₀ t) (q₀ t) ha hb hc hL hq hσ u v).symm

end DufetelleMath.MathematicalFinance
