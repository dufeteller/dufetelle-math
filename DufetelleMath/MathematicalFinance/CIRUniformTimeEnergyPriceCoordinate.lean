/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyPriceSpace

/-! A common weak price jet with one extra derivative at the light weight. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirTimeEnergyPriceCoordinateGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirTimeEnergyPriceCoordinateGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (hT : 0 ≤ T)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "S[" b "," j "]" => cirClosedEnergyGraph_component ν rate (cirEnergyMeasure ν rate (j : ℝ) b) 0
local notation "G[" b "]" => fun j : ℤ => (timeContinuousImageGraph hT (S[b,j]) : Type)
local notation "K[" b "]" => cirUniformTimeEnergyFamily ν₀ hr hT b
local notation "P[" b "," n "]" => cirUniformTimeEnergyPriceSpace ν₀ hr hT b n
local notation "X[" n "]" => (P[false,n+1] : Type)
local notation "Y[" n "]" => (P[true,n] : Type)

/-- Observe the continuous trace and Bochner energy field at a specified
price order and a specified localization center. -/
noncomputable def cirUniformTimeEnergyPriceCoordinate (b : Bool)
    [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) b)]
    (n : ℕ) (k : Fin (n+1)) (j : ℤ) : (P[b,n] : Type) →L[ℝ] G[b] j :=
  (lp.evalCLM ℝ G[b] ⊤ j).comp ((K[b]).subtypeL.comp (cirUniformTimeEnergyPriceEval ν₀ hr hT b n k))


end DufetelleMath.MathematicalFinance
