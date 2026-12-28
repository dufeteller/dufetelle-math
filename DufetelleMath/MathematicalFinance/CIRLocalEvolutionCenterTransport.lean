/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLocalFormCenterTransport
import DufetelleMath.MathematicalFinance.CIRTimeGraphCenterTransport
import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerForm
import Foundations.Analysis.ZeroTraceEvolutionIntertwining

/-! A physical CIR equation is unchanged by changing its stationary localization center. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirLocalEvolutionCenterGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirLocalEvolutionCenterGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ) (j k : ℤ) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" i "]" => cirEnergyMeasure ν rate (i : ℝ) heavy
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate μ[i] : Type)
local notation "Y[" i "]" => (V[i] →L[ℝ] ℝ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "B[" i "]" => (Lp ℝ ⊤ μ[i] : Type)
local notation "W[" i "]" => (Lp B[i] ⊤ τ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ[i] 0
local notation "J[" i "]" => hilbertPivotMass S[i]
local notation "G[" i "]" => (zeroTraceTimeGraph (μ := τ) J[i] 0 : Type)
local notation "P" => cirClosedEnergyGraph_changeCenter ν₀ hr (j : ℝ) (k : ℝ) heavy
local notation "R" => cirEnergyGraph_changeCenterDual hν hr (j : ℝ) (k : ℝ) heavy
local notation "Z" => cirZeroTraceTimeGraph_changeCenter (T := T) hν hr j k heavy

/-- Coefficients in two bands specify the same local operator when the
physical fields agree and the horizontal score absorbs the weight change. -/
theorem cirLocalPhysicalEvolution_changeCenter
    (a₀ D₀ c₀ L₀ σ₀ q₀ : W[j]) (a₁ D₁ c₁ L₁ σ₁ q₁ : W[k])
    (ha : ∀ᵐ t ∂τ, a₀ t =ᵐ[μ[j]] a₁ t) (hD : ∀ᵐ t ∂τ, D₀ t =ᵐ[μ[j]] D₁ t)
    (hc : ∀ᵐ t ∂τ, c₀ t =ᵐ[μ[j]] c₁ t) (hσ : ∀ᵐ t ∂τ, σ₀ t =ᵐ[μ[j]] σ₁ t)
    (hq : ∀ᵐ t ∂τ, q₀ t =ᵐ[μ[j]] q₁ t)
    (hL : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[j], L₀ t z = L₁ t z+cirPriceBandScore j z.1-cirPriceBandScore k z.1) :
    let A₀ := cirBochnerTranslatedSpatialForm hν hr ξ (j : ℝ) heavy false a₀ D₀ c₀ L₀ σ₀ q₀ 0
    let A₁ := cirBochnerTranslatedSpatialForm hν hr ξ (k : ℝ) heavy false a₁ D₁ c₁ L₁ σ₁ q₁ 0
    ((R).compLpL 2 τ).comp (zeroTraceEvolutionOfClass J[j] A₀) =
      (zeroTraceEvolutionOfClass J[k] A₁).comp Z := by
  intro A₀ A₁
  have he : ∀ᵐ t ∂τ, (R).comp (A₀ t) = (A₁ t).comp P := by
    filter_upwards [cirBochnerTranslatedSpatialForm_ae hν hr ξ (j : ℝ) heavy false a₀ D₀ c₀ L₀ σ₀ q₀ 0,
      cirBochnerTranslatedSpatialForm_ae hν hr ξ (k : ℝ) heavy false a₁ D₁ c₁ L₁ σ₁ q₁ 0,
      ha,hD,hc,hσ,hq,hL] with t h₀ h₁ hat hDt hct hσt hqt hLt
    have e₀ : A₀ t = cirLocalSpatialForm hν hr ξ (j : ℝ) heavy (a₀ t) (D₀ t) (c₀ t) (L₀ t) (σ₀ t) (q₀ t) := by
      simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,Bool.false_eq_true,ite_false] using h₀
    have e₁ : A₁ t = cirLocalSpatialForm hν hr ξ (k : ℝ) heavy (a₁ t) (D₁ t) (c₁ t) (L₁ t) (σ₁ t) (q₁ t) := by
      simpa only [cirPriceShiftCoefficient_zero,cirPriceShiftTestScore_zero,Bool.false_eq_true,ite_false] using h₁
    ext u v : 2
    let B := cirEnergyGraph_changeCenterTestAdjoint hν hr (j : ℝ) (k : ℝ) heavy
    change A₀ t u (B v) = A₁ t (P u) v
    calc
      _ = cirLocalSpatialForm hν hr ξ (j : ℝ) heavy (a₀ t) (D₀ t) (c₀ t) (L₀ t) (σ₀ t) (q₀ t) u (B v) :=
        congrArg (fun F : V[j] →L[ℝ] Y[j] => F u (B v)) e₀
      _ = cirLocalSpatialForm hν hr ξ (k : ℝ) heavy (a₁ t) (D₁ t) (c₁ t) (L₁ t) (σ₁ t) (q₁ t) (P u) v :=
        (cirLocalSpatialForm_changeCenter_pairing hν hr ξ (j : ℝ) (k : ℝ) heavy
          (a₀ t) (D₀ t) (c₀ t) (L₀ t) (σ₀ t) (q₀ t) (a₁ t) (D₁ t) (c₁ t) (L₁ t) (σ₁ t) (q₁ t)
          hat hDt hct hσt hqt hLt u v).symm
      _ = _ := congrArg (fun F : V[k] →L[ℝ] Y[k] => F (P u) v) e₁.symm
  exact zeroTraceEvolutionOfClass_intertwines J[j] J[k] P R
    (cirEnergyGraph_changeCenter_hilbertPivotMass hν hr (j : ℝ) (k : ℝ) heavy) A₀ A₁ he

end DufetelleMath.MathematicalFinance
