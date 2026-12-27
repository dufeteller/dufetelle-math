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
import DufetelleMath.MathematicalFinance.CIRHeavyRankOrbitJetBudget

/-! Uniform transfer of full light price jets through their centered rank source. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirHeavyProjectedRankTransferGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirHeavyProjectedRankTransferGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

private theorem norm_iteratedDeriv_of_bounded_observation {G U : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : G →L[ℝ] U) (f : ℝ → G) {k : ℕ} {d b B : ℝ} (hf : ContDiffAt ℝ k f d)
    (hL : ∀ x, ‖L x‖ ≤ b*‖x‖) (hb : 0 ≤ b) (hB : ‖iteratedDeriv k f d‖ ≤ B) :
    ‖iteratedDeriv k (L ∘ f) d‖ ≤ b*B := by
  have he : iteratedDeriv k (L ∘ f) d = L (iteratedDeriv k f d) := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    rw [L.iteratedFDeriv_comp_left hf (show (k : ℕ∞ω) ≤ k from le_rfl)]
    rfl
  exact (congrArg norm he).le.trans ((hL _).trans (mul_le_mul_of_nonneg_left hB hb))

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

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] in
/-- The actual projected rank pair on the heavy side has a price-jet
budget controlled by the whole light state and the bounded centering. -/
theorem norm_iteratedDeriv_cirBochnerProjectedHeavyRankFlux_le
    (a D c : W) (g : G) {n : ℕ} {d K budget : ℝ}
    (ha : ContDiff ℝ n (fun t => S t a)) (hD : ContDiff ℝ n (fun t => S t D))
    (hc : ContDiff ℝ n (fun t => S t c))
    (hg : ContDiff ℝ n (fun t => cirZeroTracePriceShift hν hr j false t g))
    (hK : ∀ k ≤ n, ‖iteratedDeriv k (fun t => S t a) d‖ ≤ K ∧
      ‖iteratedDeriv k (fun t => S t D) d‖ ≤ K ∧ ‖iteratedDeriv k (fun t => S t c) d‖ ≤ K)
    (hB : ∀ k ≤ n, ‖iteratedDeriv k (fun t => cirZeroTracePriceShift hν hr j false t g) d‖ ≤ budget) :
    ‖iteratedDeriv n (fun t => cirBochnerPriceShiftFluxPair hν hr j true t
      (cirBochnerHeavyRankFluxPair hν hr j a D c ((C).compLpL 2 τ g.val.1))) d‖ ≤
      (2 : ℝ)^n*cirRankOneFluxCoefficientBudget ν rate*K*(‖C‖*budget) := by
  let E : G →L[ℝ] U := (ContinuousLinearMap.fst ℝ U (Lp Y 2 τ)).comp (A).subtypeL
  let L : G →L[ℝ] U := ((C).compLpL 2 τ).comp E
  let f (t : ℝ) : G := cirZeroTracePriceShift hν hr j false t g
  let u := L g
  have hz : ContDiff ℝ n f := hg
  have hL (x : G) : ‖L x‖ ≤ ‖C‖*‖x‖ := by
    change ‖(C).compLpL 2 τ x.val.1‖ ≤ _
    exact (((C).compLpL 2 τ).le_of_opNorm_le (C).norm_compLpL_le x.val.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
  have hU : ContDiff ℝ n (L ∘ f) := L.contDiff.comp hz
  have hBudget (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k (L ∘ f) d‖ ≤ ‖C‖*budget := by
    have hkd : ContDiffAt ℝ k f d := (hz.of_le (by exact_mod_cast hk)).contDiffAt
    exact norm_iteratedDeriv_of_bounded_observation L f hkd hL (norm_nonneg C) (hB k hk)
  have h := norm_iteratedDeriv_cirBochnerHeavyRankFluxPair_le hν hr j ha hD hc hU hK hBudget
  have ht (t : ℝ) : L (f t) = (P t).compLpL 2 τ u := by
    change (C).compLpL 2 τ ((P t).compLpL 2 τ g.val.1) = (P t).compLpL 2 τ ((C).compLpL 2 τ g.val.1)
    have he := cirClosedConstantCenter_comp_priceShift hν hr j t false
    have hCL := (compLpL_comp τ 2 C (P t)).symm.trans
      ((congrArg (fun L => L.compLpL 2 τ) he).trans (compLpL_comp τ 2 (P t) C))
    exact DFunLike.congr_fun hCL g.val.1
  have he (t : ℝ) :
      cirBochnerPriceShiftFluxPair hν hr j true t (cirBochnerHeavyRankFluxPair hν hr j a D c u) =
        cirBochnerHeavyRankFluxPair hν hr j (S t a) (S t D) (S t c) ((L ∘ f) t) :=
    (cirBochnerHeavyRankFluxPair_priceShift hν hr j a D c u t).symm.trans
      (congrArg (cirBochnerHeavyRankFluxPair hν hr j (S t a) (S t D) (S t c)) (ht t).symm)
  let LHS (t : ℝ) := cirBochnerPriceShiftFluxPair hν hr j true t (cirBochnerHeavyRankFluxPair hν hr j a D c u)
  let RHS (t : ℝ) := cirBochnerHeavyRankFluxPair hν hr j (S t a) (S t D) (S t c) ((L ∘ f) t)
  have hE : iteratedDeriv n LHS d = iteratedDeriv n RHS d :=
    congrArg (fun p : ℝ → F => iteratedDeriv n p d) (funext he)
  exact (congrArg (fun x : F => ‖x‖) hE).trans_le h

end DufetelleMath.MathematicalFinance
