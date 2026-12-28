/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIREnergyPivotMarginal
import Foundations.Analysis.ZeroTracePivotObservationClosure

/-! The original gamma marginal of a continuous CIR pivot trace. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis DufetelleMath.MeasureTheory

noncomputable local instance cirTimePivotMarginalTraceGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTimePivotMarginalTraceGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "γ" => gammaMeasure ν rate
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "W" => (Lp ℝ 2 w : Type)

variable [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μe 0
local notation "J" => hilbertPivotMass S
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "G" => (zeroTraceTimeGraph (μ := τ) J 0 : Type)
local notation "M" => cirEnergyPivotMarginal hν hr j heavy

/-- A zero-initial CIR solution that is centered at almost every time
has zero gamma marginal at every date of its continuous pivot trace. -/
theorem cirEnergyPivotMarginal_zeroTrace_of_ae (hT : 0 ≤ T) (g : G)
    (h : ∀ᵐ t ∂τ, cirClosedEnergyMarginal hν hr j heavy (g.val.1 t) = 0) :
    ∀ t : Icc (0 : ℝ) T, M (zeroTracePivotTrace hT S g t) = 0 := by
  have he := cirEnergyPivotMarginal_comp_state hν hr j heavy
  have h₀ : ∀ᵐ t ∂τ, M (S (g.val.1 t)) = 0 :=
    h.mono fun t ht => (DFunLike.congr_fun he (g.val.1 t)).trans ht
  let _ : CompleteSpace V := cirClosedEnergyGraph_completeSpace ν rate μe
  exact zeroTracePivotTrace_observation_eq_zero_of_ae hT S M g h₀

end DufetelleMath.MathematicalFinance
