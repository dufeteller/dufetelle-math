/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRHeavyRankJetBudget
import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms
import Foundations.Analysis.BilinearJetNorm
import Foundations.Analysis.BochnerPairJet

/-! Uniform price jets for the heavy normalized source from light states. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2060000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirRankOrbitUniformBudgetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirRankOrbitUniformBudgetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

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
local notation "I" => ContinuousLinearMap.inl ℝ H H


/-- The translated heavy rank forcing inherits a uniform derivative budget
from the actual heavy coefficients and the light state orbit. -/
theorem norm_iteratedDeriv_cirBochnerHeavyRankFluxOrbit_le
    (a D c : W) (u : U) {n : ℕ} {d K L : ℝ}
    (ha : ContDiff ℝ n (fun t => S t a)) (hD : ContDiff ℝ n (fun t => S t D))
    (hc : ContDiff ℝ n (fun t => S t c)) (hu : ContDiff ℝ n (fun t => (P t).compLpL 2 τ u))
    (hK : ∀ k ≤ n, ‖iteratedDeriv k (fun t => S t a) d‖ ≤ K ∧
      ‖iteratedDeriv k (fun t => S t D) d‖ ≤ K ∧ ‖iteratedDeriv k (fun t => S t c) d‖ ≤ K)
    (hL : ∀ k ≤ n, ‖iteratedDeriv k (fun t => (P t).compLpL 2 τ u) d‖ ≤ L) :
    ‖iteratedDeriv n (fun t => cirBochnerPriceShiftFluxPair hν hr j true t
      (cirBochnerHeavyRankFluxPair hν hr j a D c u)) d‖ ≤
      (2 : ℝ)^n*cirRankOneFluxCoefficientBudget ν rate*K*L := by
  have he : (fun t => cirBochnerPriceShiftFluxPair hν hr j true t
      (cirBochnerHeavyRankFluxPair hν hr j a D c u)) = fun t =>
      cirBochnerHeavyRankFluxPair hν hr j (S t a) (S t D) (S t c) ((P t).compLpL 2 τ u) :=
    funext fun t => (cirBochnerHeavyRankFluxPair_priceShift hν hr j a D c u t).symm
  rw [he]
  exact norm_iteratedDeriv_cirBochnerHeavyRankFluxPair_le hν hr j ha hD hc hu hK hL

end DufetelleMath.MathematicalFinance
