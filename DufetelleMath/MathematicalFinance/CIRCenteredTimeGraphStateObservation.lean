/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeGraphTranslationGroup
import Foundations.Analysis.BochnerOperatorComposition

/-! A bounded observation from the centered CIR time graph to the full spatial Bochner state. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirCenteredTimeGraphObservationGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCenteredTimeGraphObservationSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j false)]

local notation "μ₀" => cirEnergyMeasure ν rate j false
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ₀ : Type)
local notation "Vc" => (cirCenteredGraphSubmodule hν hr j false : Type)
local notation "U" => (Lp V 2 τ : Type)
local notation "Uc" => (Lp Vc 2 τ : Type)
local notation "P" => fun d : ℝ => cirClosedEnergyGraph_priceShift (lt_trans zero_lt_one hν) hr j d false
local notation "Pc" => fun d : ℝ => cirCenteredGraph_priceShift hν hr j d false
local notation "Jc" => cirCenteredGraphMass hν hr j false
local notation "Gc" => (zeroTraceTimeGraph (μ := τ) Jc 0 : Type)
local notation "I" => Submodule.subtypeL (cirCenteredGraphSubmodule hν hr j false)


/-- Observation of the full spatial Bochner state from the centered time graph. -/
noncomputable def cirCenteredTimeGraphStateObservation : Gc →L[ℝ] U :=
  let E := (ContinuousLinearMap.fst ℝ Uc (Lp (Vc →L[ℝ] ℝ) 2 τ)).comp
    (zeroTraceTimeGraph (μ := τ) Jc 0).subtypeL
  ((I).compLpL 2 τ).comp E

/-- The state observation is contractive in the graph norm. -/
theorem norm_cirCenteredTimeGraphStateObservation_apply_le (g : Gc) :
    ‖cirCenteredTimeGraphStateObservation hν hr j g‖ ≤ ‖g‖ := by
  let L : Uc →L[ℝ] U := (I).compLpL 2 τ
  have hL : ‖L‖ ≤ 1 := ((I).norm_compLpL_le).trans (Submodule.norm_subtypeL_le _)
  have he : ‖L g.val.1‖ ≤ ‖g.val.1‖ := by
    simpa only [one_mul] using L.le_of_opNorm_le hL g.val.1
  exact he.trans (norm_fst_le g.val)

/-- Price translation commutes with the observation of the full spatial
Bochner state from the centered time graph. -/
theorem cirCenteredTimeGraphStateObservation_priceShift (g : Gc) (d : ℝ) :
    cirCenteredTimeGraphStateObservation hν hr j (cirCenteredZeroTracePriceShift hν hr j false d g) =
      (P d).compLpL 2 τ (cirCenteredTimeGraphStateObservation hν hr j g) := by
  change (I).compLpL 2 τ ((Pc d).compLpL 2 τ g.val.1) = (P d).compLpL 2 τ ((I).compLpL 2 τ g.val.1)
  have hI : (I).comp (Pc d) = (P d).comp I := rfl
  have h₁ := DFunLike.congr_fun (compLpL_comp τ 2 I (Pc d)) g.val.1
  have h₂ := DFunLike.congr_fun (compLpL_comp τ 2 (P d) I) g.val.1
  have h₃ := congrArg (fun M : Vc →L[ℝ] V => M.compLpL 2 τ g.val.1) hI
  exact h₁.symm.trans (h₃.trans h₂)

end DufetelleMath.MathematicalFinance
