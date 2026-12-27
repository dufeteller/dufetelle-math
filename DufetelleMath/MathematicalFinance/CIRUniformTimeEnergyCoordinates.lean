/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyFamily
import DufetelleMath.MathematicalFinance.CIRTimeGraphShiftWeakDerivative

/-! Complete uniformly localized time-energy spaces with weak price jets. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 150000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirUniformTimePriceJetGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirUniformTimePriceJetGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "μ" => fun j : ℤ => cirEnergyMeasure ν rate (j : ℝ) heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "S" => fun j : ℤ => cirClosedEnergyGraph_component ν rate (μ j) 0
local notation "V" => fun j : ℤ => (cirClosedEnergyGraph ν rate (μ j) : Type)
local notation "H" => fun j : ℤ => (Lp ℝ 2 (μ j) : Type)
local notation "Θ" => Icc (0 : ℝ) T
local notation "G" => fun j : ℤ => (timeContinuousImageGraph hT (S j) : Type)
local notation "X" => (cirUniformTimeEnergyFamily hν hr hT heavy : Type)
local notation "C" => ℤ × cirInteriorTests

/-- Evaluation of one local spatial energy path from a compatible family. -/
noncomputable def cirUniformTimeEnergyCoordinate (j : ℤ) : X →L[ℝ] Lp (V j) 2 τ :=
  let E := lp.evalCLM ℝ G ⊤ j
  let R := (ContinuousLinearMap.snd ℝ C(Θ,H j) (Lp (V j) 2 τ)).comp (timeContinuousImageGraph hT (S j)).subtypeL
  R.comp (E.comp (cirUniformTimeEnergyFamily hν hr hT heavy).subtypeL)

/-- The compact weak price tests evaluated in one of the local energy coordinates. -/
noncomputable def cirUniformTimeEnergyPriceTest (p : C) : X →L[ℝ] Lp ℝ 2 τ :=
  ((cirPriceValueTest hν hr (p.1 : ℝ) heavy p.2).compLpL 2 τ).comp
    (cirUniformTimeEnergyCoordinate hν hr hT heavy p.1)

/-- The negative price derivative of the same compact test. -/
noncomputable def cirUniformTimeEnergyWeakDerivativeTest (p : C) : X →L[ℝ] Lp ℝ 2 τ :=
  ((cirPriceWeakDerivativeTest hν hr (p.1 : ℝ) heavy p.2).compLpL 2 τ).comp
    (cirUniformTimeEnergyCoordinate hν hr hT heavy p.1)

end DufetelleMath.MathematicalFinance
