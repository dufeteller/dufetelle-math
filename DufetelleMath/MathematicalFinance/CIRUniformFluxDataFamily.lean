/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyFamily

/-! Uniformly localized compatible normalized CIR flux pairs. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (heavy : Bool)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "μ" => fun j : ℤ => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H" => fun j : ℤ => (Lp ℝ 2 (μ j) : Type)
local notation "F" => fun j : ℤ => (Lp (H j × H j) 2 τ : Type)

/-- The state-space center change acts on each normalized flux field in
the energy pivot and preserves its physical value. -/
noncomputable def cirBochnerFluxData_changeCenter (j k : ℤ) : F j →L[ℝ] F k :=
  ((cirEnergyPivot_changeCenter hν hr heavy j k).prodMap
    (cirEnergyPivot_changeCenter hν hr heavy j k)).compLpL 2 τ

/-- At one weight, a physical normalized source is a compatible family
of horizontal and vertical flux pairs with a finite uniform budget. -/
noncomputable def cirUniformFluxDataFamily : Submodule ℝ (lp F ⊤) :=
  uniformCompatibleFamily (cirBochnerFluxData_changeCenter (T := T) hν hr heavy)

/-- Compatible flux pairs form a complete space in the uniform norm. -/
theorem completeSpace_cirUniformFluxDataFamily : CompleteSpace (cirUniformFluxDataFamily (T := T) hν hr heavy) :=
  completeSpace_uniformCompatibleFamily (cirBochnerFluxData_changeCenter (T := T) hν hr heavy)

/-- Pointwise evaluation of the flux family in one band. -/
noncomputable def cirUniformFluxDataFamily_eval (j : ℤ) :
    (cirUniformFluxDataFamily (T := T) hν hr heavy : Type) →L[ℝ] F j :=
  (lp.evalCLM ℝ F ⊤ j).comp (cirUniformFluxDataFamily (T := T) hν hr heavy).subtypeL

end DufetelleMath.MathematicalFinance
