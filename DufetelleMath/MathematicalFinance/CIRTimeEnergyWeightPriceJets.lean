/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRWeightPriceStateCommutation
import DufetelleMath.MathematicalFinance.CIRTimeEnergyWeightAgreement
import DufetelleMath.MathematicalFinance.CIRTimeGraphTranslationGroup
import Foundations.Analysis.ObservedOrbitJetIntertwining

/-! Compatibility of the continuous time-energy price jets at the two stationary weights. -/

open MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirWeightPriceJetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirWeightPriceJetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μ[" b "]" => cirEnergyMeasure ν rate j b
local notation "S[" b "]" => cirClosedEnergyGraph_component ν rate μ[b] 0
local notation "J[" b "]" => hilbertPivotMass S[b]
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G[" b "]" => (zeroTraceTimeGraph (μ := τ) J[b] 0 : Type)
local notation "E[" b "]" => zeroTraceTimeEnergyEmbedding hT S[b]
local notation "H[" b "]" => cirZeroTracePriceShift (T := T) hν hr j b
local notation "P[" b "]" => fun d => cirClosedEnergyGraph_priceShift ν₀ hr j d b
local notation "M" => cirTimeEnergy_restrictHeavy hν hr j hT

/-- The state equality in the two-weight inverse identifies the
continuous time-energy representatives of every horizontal translate. -/
theorem cirTimeEnergy_restrictHeavy_priceShift (g₀ : G[false]) (g₁ : G[true])
    (hμ : μ[false] ≤ (1 : ℝ≥0∞) • μ[true])
    (h : (cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ).compLpL 2 τ g₁.val.1 = g₀.val.1)
    (d : ℝ) : M (E[true] (H[true] d g₁)) = E[false] (H[false] d g₀) := by
  apply cirTimeEnergy_restrictHeavy_eq_of_zeroTraceState hν hr j hT _ _ hμ
  let Q := cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ
  change Q.compLpL 2 τ ((P[true] d).compLpL 2 τ g₁.val.1) = (P[false] d).compLpL 2 τ g₀.val.1
  have hComm := cirClosedEnergyGraph_restrictHeavy_comp_priceShift ν₀ hr j d hμ
  have he := (compLpL_comp (p := 2) (μ := τ) Q (P[true] d)).symm.trans
    ((congrArg (fun L => L.compLpL 2 τ) hComm).trans (compLpL_comp (p := 2) (μ := τ) (P[false] d) Q))
  exact (DFunLike.congr_fun he g₁.val.1).trans (congrArg (fun x => (P[false] d).compLpL 2 τ x) h)

/-- Common price derivatives of the light and heavy states are identical
as continuous time-energy states after weight restriction. -/
theorem cirTimeEnergy_restrictHeavy_priceJet (g₀ : G[false]) (g₁ : G[true])
    (hμ : μ[false] ≤ (1 : ℝ≥0∞) • μ[true])
    (h : (cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ).compLpL 2 τ g₁.val.1 = g₀.val.1)
    {n : ℕ} (h₀ : ContDiff ℝ n (fun d => H[false] d g₀)) (h₁ : ContDiff ℝ n (fun d => H[true] d g₁)) :
    M (E[true] (iteratedDeriv n (fun d => H[true] d g₁) 0)) =
      E[false] (iteratedDeriv n (fun d => H[false] d g₀) 0) := by
  let C := timeContinuousImageGraph hT S[false]
  let A : G[true] →L[ℝ] (C : Type) := (M).comp E[true]
  let B : G[false] →L[ℝ] (C : Type) := E[false]
  have he (d : ℝ) : A (H[true] d g₁) = B (H[false] d g₀) :=
    cirTimeEnergy_restrictHeavy_priceShift hν hr hT j g₀ g₁ hμ h d
  change A (iteratedDeriv n (fun d => H[true] d g₁) 0) = B (iteratedDeriv n (fun d => H[false] d g₀) 0)
  exact @observed_iteratedDeriv_eq G[true] G[false] (C : Type)
    (zeroTraceTimeGraph (μ := τ) J[true] 0).normedAddCommGroup (zeroTraceTimeGraph (μ := τ) J[true] 0).normedSpace
    (zeroTraceTimeGraph (μ := τ) J[false] 0).normedAddCommGroup (zeroTraceTimeGraph (μ := τ) J[false] 0).normedSpace
    C.normedAddCommGroup C.normedSpace A B (fun d => H[true] d g₁) (fun d => H[false] d g₀) n h₁ h₀ he

end DufetelleMath.MathematicalFinance
