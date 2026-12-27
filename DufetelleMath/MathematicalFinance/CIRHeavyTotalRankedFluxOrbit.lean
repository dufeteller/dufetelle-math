/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredProjectionPriceShift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import DufetelleMath.MathematicalFinance.CIRLocalTranslatedEvolutionRegularity
import DufetelleMath.MathematicalFinance.CIRProjectedHeavyRankFluxJets

/-! Physical heavy source orbit after adding the projected light rank correction. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirHeavyTotalRankOrbitGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirHeavyTotalRankOrbitGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "B" => (Lp ℝ ⊤ μ₁ : Type)
local notation "H" => (Lp ℝ 2 μ₁ : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "U" => (Lp V 2 τ : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "S" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j true τ d
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d false
local notation "J" => hilbertPivotMass (cirClosedEnergyGraph_component ν rate μ₀ 0)
local notation "A" => zeroTraceTimeGraph (μ := τ) J 0
local notation "G" => (A : Type)
local notation "Y" => (V →L[ℝ] ℝ)

local notation "C" => ContinuousLinearMap.id ℝ V-cirClosedConstantMeanLift hν hr j false

/-- The actual centered heavy rank source has the price smoothness
of the full light state and of the heavy coefficient fields. -/
theorem contDiff_cirBochnerProjectedHeavyRankFluxOrbit (a D c : W) (g : G) {n : ℕ∞ω}
    (ha : ContDiff ℝ n (fun t => S t a)) (hD : ContDiff ℝ n (fun t => S t D))
    (hc : ContDiff ℝ n (fun t => S t c))
    (hg : ContDiff ℝ n (fun t => cirZeroTracePriceShift hν hr j false t g)) :
    ContDiff ℝ n (fun t => cirBochnerPriceShiftFluxPair hν hr j true t
      (cirBochnerHeavyRankFluxPair hν hr j a D c ((C).compLpL 2 τ g.val.1))) := by
  let E : G →L[ℝ] U := (ContinuousLinearMap.fst ℝ U (Lp Y 2 τ)).comp (A).subtypeL
  let L : G →L[ℝ] U := ((C).compLpL 2 τ).comp E
  let f (t : ℝ) : G := cirZeroTracePriceShift hν hr j false t g
  let u := L g
  have ht (t : ℝ) : L (f t) = (P t).compLpL 2 τ u := by
    change (C).compLpL 2 τ ((P t).compLpL 2 τ g.val.1) = (P t).compLpL 2 τ ((C).compLpL 2 τ g.val.1)
    have he := cirClosedConstantCenter_comp_priceShift hν hr j t false
    have hCL := (compLpL_comp τ 2 C (P t)).symm.trans
      ((congrArg (fun L : V →L[ℝ] V => L.compLpL 2 τ) he).trans (compLpL_comp τ 2 (P t) C))
    exact DFunLike.congr_fun hCL g.val.1
  have hU : ContDiff ℝ n (fun t => (P t).compLpL 2 τ u) :=
    (funext ht) ▸ (L.contDiff.comp hg)
  exact contDiff_cirBochnerHeavyRankFluxPairOrbit hν hr j a D c u ha hD hc hU

/-- The actual total heavy normalized flux has the sum of the raw and
projected-rank derivative budgets. -/
theorem norm_iteratedDeriv_cirBochnerHeavyTotalRankedFluxOrbit_le (a D c : W) (g : G) (f : F)
    {n : ℕ} {d K B₀ B₁ : ℝ}
    (ha : ContDiff ℝ n (fun t => S t a)) (hD : ContDiff ℝ n (fun t => S t D))
    (hc : ContDiff ℝ n (fun t => S t c)) (hg : ContDiff ℝ n (fun t => cirZeroTracePriceShift hν hr j false t g))
    (hf : ContDiff ℝ n (fun t => cirBochnerPriceShiftFluxPair hν hr j true t f))
    (hK : ∀ k ≤ n, ‖iteratedDeriv k (fun t => S t a) d‖ ≤ K ∧
      ‖iteratedDeriv k (fun t => S t D) d‖ ≤ K ∧ ‖iteratedDeriv k (fun t => S t c) d‖ ≤ K)
    (hB₀ : ‖iteratedDeriv n (fun t => cirBochnerPriceShiftFluxPair hν hr j true t f) d‖ ≤ B₀)
    (hB₁ : ∀ k ≤ n, ‖iteratedDeriv k (fun t => cirZeroTracePriceShift hν hr j false t g) d‖ ≤ B₁) :
    let r := cirBochnerHeavyRankFluxPair hν hr j a D c ((C).compLpL 2 τ g.val.1)
    ‖iteratedDeriv n (fun t => cirBochnerPriceShiftFluxPair hν hr j true t (f+r)) d‖ ≤
      B₀+(2 : ℝ)^n*cirRankOneFluxCoefficientBudget ν rate*K*(‖C‖*B₁) := by
  intro r
  let U₀ (t : ℝ) := cirBochnerPriceShiftFluxPair hν hr j true t f
  let U₁ (t : ℝ) := cirBochnerPriceShiftFluxPair hν hr j true t r
  have hR : ContDiff ℝ n U₁ := contDiff_cirBochnerProjectedHeavyRankFluxOrbit hν hr j a D c g ha hD hc hg
  have he : (fun t => cirBochnerPriceShiftFluxPair hν hr j true t (f+r)) = U₀+U₁ :=
    funext fun t => map_add (cirBochnerPriceShiftFluxPair hν hr j true t) f r
  have hb : ‖iteratedDeriv n U₁ d‖ ≤ (2 : ℝ)^n*cirRankOneFluxCoefficientBudget ν rate*K*(‖C‖*B₁) :=
    norm_iteratedDeriv_cirBochnerProjectedHeavyRankFlux_le hν hr j a D c g ha hD hc hg hK hB₁
  have h₀ : ContDiffAt ℝ n U₀ d := hf.contDiffAt
  rw [he,iteratedDeriv_add h₀ hR.contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add hB₀ hb)

end DufetelleMath.MathematicalFinance
