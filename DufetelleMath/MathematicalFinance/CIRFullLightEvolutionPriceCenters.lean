/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRProjectedRankLoadPriceCenters
import DufetelleMath.MathematicalFinance.CIRFullLinearizedBochnerForm
import DufetelleMath.MathematicalFinance.CIRLocalEvolutionCenterTransport

/-! A physical CIR equation is unchanged by changing its stationary localization center. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCompleteLightEvolutionCenterGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCompleteLightEvolutionCenterGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ : ℝ) (j k : ℤ)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) false)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" i "]" => cirEnergyMeasure ν rate (i : ℝ) false
local notation "V[" i "]" => (cirClosedEnergyGraph ν rate μ[i] : Type)
local notation "Y[" i "]" => (V[i] →L[ℝ] ℝ)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "B[" i "]" => (Lp ℝ ⊤ μ[i] : Type)
local notation "W[" i "]" => (Lp B[i] ⊤ τ : Type)
local notation "S[" i "]" => cirClosedEnergyGraph_component ν rate μ[i] 0
local notation "J[" i "]" => hilbertPivotMass S[i]
local notation "G[" i "]" => (zeroTraceTimeGraph (μ := τ) J[i] 0 : Type)
local notation "P" => cirClosedEnergyGraph_changeCenter ν₀ hr (j : ℝ) (k : ℝ) false
local notation "R" => cirEnergyGraph_changeCenterDual hν hr (j : ℝ) (k : ℝ) false
local notation "Z" => cirZeroTraceTimeGraph_changeCenter (T := T) hν hr j k false

/-- The physical complete light evolution represents the same equation at
both centers. The local part and the gamma-centered rank correction carry
exactly the same transpose on tests. -/
theorem cirFullLightEvolution_changeCenter
    (a₀ D₀ c₀ L₀ q₀ : W[j]) (a₁ D₁ c₁ L₁ q₁ : W[k])
    (ha : ∀ᵐ t ∂τ, a₀ t =ᵐ[μ[j]] a₁ t) (hD : ∀ᵐ t ∂τ, D₀ t =ᵐ[μ[j]] D₁ t)
    (hc : ∀ᵐ t ∂τ, c₀ t =ᵐ[μ[j]] c₁ t) (hq : ∀ᵐ t ∂τ, q₀ t =ᵐ[μ[j]] q₁ t)
    (hL : ∀ᵐ t ∂τ, ∀ᵐ z ∂μ[j], L₀ t z = L₁ t z+cirPriceBandScore j z.1-cirPriceBandScore k z.1) :
    let A₀ := cirFullLinearizedBochnerSpatialForm hν hr ξ (j : ℝ) a₀ D₀ c₀ L₀ q₀
    let A₁ := cirFullLinearizedBochnerSpatialForm hν hr ξ (k : ℝ) a₁ D₁ c₁ L₁ q₁
    ((R).compLpL 2 τ).comp (zeroTraceEvolutionOfClass J[j] A₀) =
      (zeroTraceEvolutionOfClass J[k] A₁).comp Z := by
  intro A₀ A₁
  have he : ∀ᵐ t ∂τ, (R).comp (A₀ t) = (A₁ t).comp P := by
    filter_upwards [cirFullLinearizedBochnerSpatialForm_ae hν hr ξ (j : ℝ) a₀ D₀ c₀ L₀ q₀,
      cirFullLinearizedBochnerSpatialForm_ae hν hr ξ (k : ℝ) a₁ D₁ c₁ L₁ q₁,
      ha,hD,hc,hq,hL] with t h₀ h₁ hat hDt hct hqt hLt
    let V₀ := cirFullLinearizedSpatialForm hν hr (j : ℝ) ξ (a₀ t) (D₀ t) (c₀ t) (L₀ t) (q₀ t)
    let V₁ := cirFullLinearizedSpatialForm hν hr (k : ℝ) ξ (a₁ t) (D₁ t) (c₁ t) (L₁ t) (q₁ t)
    let B₀ := cirLocalSpatialForm hν hr ξ (j : ℝ) false (a₀ t) (D₀ t) (c₀ t) (L₀ t) 0 (q₀ t)
    let B₁ := cirLocalSpatialForm hν hr ξ (k : ℝ) false (a₁ t) (D₁ t) (c₁ t) (L₁ t) 0 (q₁ t)
    let R₀ := cirFullLightProjectedRankSource hν hr (j : ℝ) (a₀ t) (D₀ t) (c₀ t) (L₀ t)
    let R₁ := cirFullLightProjectedRankSource hν hr (k : ℝ) (a₁ t) (D₁ t) (c₁ t) (L₁ t)
    let L := cirEnergyGraph_changeCenterTestAdjoint hν hr (j : ℝ) (k : ℝ) false
    have h₀' : A₀ t = V₀ := h₀
    have h₁' : A₁ t = V₁ := h₁
    have hRank₀ : V₀+R₀ = B₀ :=
      cirFullLinearizedSpatialForm_add_projectedRank_eq_local hν hr (j : ℝ) ξ (a₀ t) (D₀ t) (c₀ t) (L₀ t) (q₀ t)
    have hRank₁ : V₁+R₁ = B₁ :=
      cirFullLinearizedSpatialForm_add_projectedRank_eq_local hν hr (k : ℝ) ξ (a₁ t) (D₁ t) (c₁ t) (L₁ t) (q₁ t)
    have hσ : (fun z => (0 : B[j]) z) =ᵐ[μ[j]] (fun z => (0 : B[k]) z) := by
      have hAC := Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_center_le ν₀ hr (k : ℝ) (j : ℝ) false)
      exact (Lp.coeFn_zero ℝ ⊤ μ[j]).trans (hAC.ae_eq (Lp.coeFn_zero ℝ ⊤ μ[k])).symm
    ext u v : 2
    change A₀ t u (L v) = A₁ t (P u) v
    have h₀u : V₀ u (L v)+R₀ u (L v) = B₀ u (L v) := congrArg (fun E : V[j] →L[ℝ] Y[j] => E u (L v)) hRank₀
    have h₁u : V₁ (P u) v+R₁ (P u) v = B₁ (P u) v := congrArg (fun E : V[k] →L[ℝ] Y[k] => E (P u) v) hRank₁
    have hB : B₁ (P u) v = B₀ u (L v) :=
      cirLocalSpatialForm_changeCenter_pairing hν hr ξ (j : ℝ) (k : ℝ) false
        (a₀ t) (D₀ t) (c₀ t) (L₀ t) 0 (q₀ t) (a₁ t) (D₁ t) (c₁ t) (L₁ t) 0 (q₁ t)
        hat hDt hct hσ hqt hLt u v
    have hR : R₀ u (L v) = R₁ (P u) v :=
      DFunLike.congr_fun (cirFullLightProjectedRankSource_changeCenter hν hr (j : ℝ) (k : ℝ)
        (a₀ t) (D₀ t) (c₀ t) (L₀ t) (a₁ t) (D₁ t) (c₁ t) (L₁ t) hat hDt hct hLt u) v
    calc
      _ = V₀ u (L v) := congrArg (fun E : V[j] →L[ℝ] Y[j] => E u (L v)) h₀'
      _ = V₁ (P u) v := by linarith only [h₀u,h₁u,hB,hR]
      _ = _ := congrArg (fun E : V[k] →L[ℝ] Y[k] => E (P u) v) h₁'.symm
  exact zeroTraceEvolutionOfClass_intertwines J[j] J[k] P R
    (cirEnergyGraph_changeCenter_hilbertPivotMass hν hr (j : ℝ) (k : ℝ) false) A₀ A₁ he

end DufetelleMath.MathematicalFinance
