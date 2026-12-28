/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeGraphCenterMass
import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyFamily
import Foundations.Analysis.ZeroTraceTimeEnergyEmbedding

/-! Simultaneous change of center in the zero-trace graph and continuous pivot. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTimeGraphCenterTransportGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTimeGraphCenterTransportSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

local instance cirTimeGraphCenterTransportComplete (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : CompleteSpace ↥(cirClosedEnergyGraph ν rate μ) :=
  cirClosedEnergyGraph_completeSpace ν rate μ

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j k : ℤ) (heavy : Bool)
  [∀ i : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (i : ℝ) heavy)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "μj" => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "μk" => cirEnergyMeasure ν rate (k : ℝ) heavy
local notation "Sj" => cirClosedEnergyGraph_component ν rate μj 0
local notation "Sk" => cirClosedEnergyGraph_component ν rate μk 0
local notation "Jj" => hilbertPivotMass Sj
local notation "Jk" => hilbertPivotMass Sk
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "Gj" => (zeroTraceTimeGraph (μ := τ) Jj 0 : Type)
local notation "Gk" => (zeroTraceTimeGraph (μ := τ) Jk 0 : Type)
local notation "P" => cirClosedEnergyGraph_changeCenter ν₀ hr (j : ℝ) (k : ℝ) heavy
local notation "Q" => cirEnergyGraph_changeCenterDual hν hr (j : ℝ) (k : ℝ) heavy

/-- The state and dual time derivative change price weight together by
means of the exact mass intertwining equation. -/
noncomputable def cirZeroTraceTimeGraph_changeCenter : Gj →L[ℝ] Gk :=
  zeroTraceTimeGraphMap Jj Jk 0 P Q (cirEnergyGraph_changeCenter_hilbertPivotMass hν hr (j : ℝ) (k : ℝ) heavy)

/-- The continuous-pivot representative either follows the change of
center of the weak time graph or is transported directly. -/
theorem cirZeroTraceTimeGraph_changeCenter_trace (hT : 0 ≤ T) (g : Gj) :
    zeroTraceTimeEnergyEmbedding hT Sk (cirZeroTraceTimeGraph_changeCenter hν hr j k heavy g) =
      cirTimeEnergy_changeCenter ν₀ hr hT heavy j k (zeroTraceTimeEnergyEmbedding hT Sj g) :=
  zeroTraceTimeEnergyEmbedding_intertwines hT Sj Sk P (cirEnergyPivot_changeCenter ν₀ hr heavy j k)
    (cirClosedEnergyGraph_changeCenter_comp_state ν₀ hr heavy j k)
    (cirZeroTraceTimeGraph_changeCenter hν hr j k heavy) (fun _ => rfl) g

end DufetelleMath.MathematicalFinance
