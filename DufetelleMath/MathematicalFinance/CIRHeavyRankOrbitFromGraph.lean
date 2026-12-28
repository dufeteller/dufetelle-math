/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredTimeGraphStateObservation
import Foundations.Analysis.ContractivePriceJetObservation
import DufetelleMath.MathematicalFinance.CIRHeavyEvolutionPriceRegularity
import DufetelleMath.MathematicalFinance.CIRHeavyRankOrbitJetBudget

/-! A contractive transfer of light time-graph jets to the heavy rank source. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirHeavyRankTransferGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirHeavyRankTransferGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j false : Type)
local notation "B" => (Lp ℝ ⊤ μ₁ : Type)
local notation "H" => (Lp ℝ 2 μ₁ : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "U" => (Lp V 2 τ : Type)
local notation "Uc" => (Lp Vc 2 τ : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "S" => fun d : ℝ => cirBochnerPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j true τ d
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d false
local notation "Pc" => fun d : ℝ => cirCenteredGraph_priceShift hν hr j d false
local notation "Jc" => cirCenteredGraphMass hν hr j false
local notation "Gc" => (zeroTraceTimeGraph (μ := τ) Jc 0 : Type)
local notation "I" => Submodule.subtypeL (cirCenteredGraphSubmodule hν hr j false)

omit [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)] in
/-- The heavy rank-flux jets are bounded by the coefficient jets and the
actual centered light time-graph jets. -/
theorem norm_iteratedDeriv_cirBochnerHeavyRankFluxOrbit_of_centeredGraph_le
    (a D c : W) (g : Gc) {n : ℕ} {d K budget : ℝ}
    (ha : ContDiff ℝ n (fun t => S t a)) (hD : ContDiff ℝ n (fun t => S t D))
    (hc : ContDiff ℝ n (fun t => S t c))
    (hg : ContDiff ℝ n (fun t => cirCenteredZeroTracePriceShift hν hr j false t g))
    (hK : ∀ k ≤ n, ‖iteratedDeriv k (fun t => S t a) d‖ ≤ K ∧
      ‖iteratedDeriv k (fun t => S t D) d‖ ≤ K ∧ ‖iteratedDeriv k (fun t => S t c) d‖ ≤ K)
    (hB : ∀ k ≤ n, ‖iteratedDeriv k (fun t => cirCenteredZeroTracePriceShift hν hr j false t g) d‖ ≤ budget) :
    ‖iteratedDeriv n (fun t => cirBochnerPriceShiftFluxPair hν hr j true t
      (cirBochnerHeavyRankFluxPair hν hr j a D c ((I).compLpL 2 τ g.val.1))) d‖ ≤
      (2 : ℝ)^n*cirRankOneFluxCoefficientBudget ν rate*K*budget := by
  let L : Gc →L[ℝ] U := cirCenteredTimeGraphStateObservation hν hr j
  let f (t : ℝ) : Gc := cirCenteredZeroTracePriceShift hν hr j false t g
  let u := L g
  have hz : ContDiff ℝ n f := hg
  have hL : ∀ x : Gc, ‖L x‖ ≤ ‖x‖ := norm_cirCenteredTimeGraphStateObservation_apply_le hν hr j
  have hU : ContDiff ℝ n (L ∘ f) := L.contDiff.comp hz
  have hBudget (k : ℕ) (hk : k ≤ n) : ‖iteratedDeriv k (L ∘ f) d‖ ≤ budget := by
    have hkd : ContDiffAt ℝ k f d := (hz.of_le (by exact_mod_cast hk)).contDiffAt
    have he := norm_iteratedDeriv_of_contractive_observation L f hkd hL
    exact he.trans (hB k hk)
  have h := norm_iteratedDeriv_cirBochnerHeavyRankFluxPair_le hν hr j ha hD hc hU hK hBudget
  have ht (t : ℝ) : L (f t) = (P t).compLpL 2 τ u := cirCenteredTimeGraphStateObservation_priceShift hν hr j g t
  have he (t : ℝ) :
      cirBochnerPriceShiftFluxPair hν hr j true t (cirBochnerHeavyRankFluxPair hν hr j a D c u) =
        cirBochnerHeavyRankFluxPair hν hr j (S t a) (S t D) (S t c) ((L ∘ f) t) := by
    exact (cirBochnerHeavyRankFluxPair_priceShift hν hr j a D c u t).symm.trans
      (congrArg (cirBochnerHeavyRankFluxPair hν hr j (S t a) (S t D) (S t c)) (ht t).symm)
  let LHS (t : ℝ) := cirBochnerPriceShiftFluxPair hν hr j true t (cirBochnerHeavyRankFluxPair hν hr j a D c u)
  let RHS (t : ℝ) := cirBochnerHeavyRankFluxPair hν hr j (S t a) (S t D) (S t c) ((L ∘ f) t)
  have hE : iteratedDeriv n LHS d = iteratedDeriv n RHS d :=
    congrArg (fun p : ℝ → F => iteratedDeriv n p d) (funext he)
  exact (congrArg (fun x : F => ‖x‖) hE).trans_le h

end DufetelleMath.MathematicalFinance
