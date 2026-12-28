/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeEnergyWeightRestriction
import Foundations.Analysis.ZeroTraceTimeEnergyEmbedding

/-! Weighted weak solutions with the same energy state have the same continuous pivot. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTimeEnergyAgreementGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTimeEnergyAgreementGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

local instance cirTimeEnergyAgreementGraphComplete (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : CompleteSpace ↥(cirClosedEnergyGraph ν rate μ) :=
  cirClosedEnergyGraph_completeSpace ν rate μ

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j true)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "μ₁" => cirEnergyMeasure ν rate j true
local notation "S₀" => cirClosedEnergyGraph_component ν rate μ₀ 0
local notation "S₁" => cirClosedEnergyGraph_component ν rate μ₁ 0
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G₀" => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S₀) 0 : Type)
local notation "G₁" => (zeroTraceTimeGraph (μ := τ) (hilbertPivotMass S₁) 0 : Type)

/-- The state equality from the two-weight weak inverse also identifies
the entire continuous trace after restriction to the light measure. -/
theorem cirTimeEnergy_restrictHeavy_eq_of_zeroTraceState (hT : 0 ≤ T) (g₀ : G₀) (g₁ : G₁)
    (hμ : μ₀ ≤ (1 : ℝ≥0∞) • μ₁)
    (he : (cirClosedEnergyGraph_restrictMeasure ν rate ENNReal.one_ne_top hμ).compLpL 2 τ g₁.val.1 = g₀.val.1) :
    cirTimeEnergy_restrictHeavy hν hr j hT (zeroTraceTimeEnergyEmbedding hT S₁ g₁) =
      zeroTraceTimeEnergyEmbedding hT S₀ g₀ := by
  apply timeContinuousImageGraph_eq_of_energy_initial hT S₀
  · exact he
  · let t₀ : Icc (0 : ℝ) T := ⟨0,left_mem_Icc.mpr hT⟩
    let L := Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.one_ne_top hμ
    change L (zeroTracePivotTrace hT S₁ g₁ t₀) = zeroTracePivotTrace hT S₀ g₀ t₀
    have h₁ : zeroTracePivotTrace hT S₁ g₁ t₀ = 0 := (zeroTracePivotTrace_spec hT S₁ g₁).1
    have h₀ : zeroTracePivotTrace hT S₀ g₀ t₀ = 0 := (zeroTracePivotTrace_spec hT S₀ g₀).1
    exact (congrArg (fun u => L u) h₁).trans ((map_zero L).trans h₀.symm)

end DufetelleMath.MathematicalFinance
