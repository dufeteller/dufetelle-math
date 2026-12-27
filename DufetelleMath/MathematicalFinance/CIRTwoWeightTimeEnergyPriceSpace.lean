/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTimeEnergyWeightRestriction
import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyPriceCoordinate
import Foundations.Analysis.CompatibleObservationPackage

/-! A common weak price jet with one extra derivative at the light weight. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirAgreementTimePriceGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirAgreementTimePriceGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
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

private noncomputable def light_observation (n : ℕ) (i : Fin (n+1) × ℤ) :=
  cirUniformTimeEnergyPriceCoordinate hν hr hT false (n+1) i.1.castSucc i.2

private noncomputable def heavy_observation (n : ℕ) (i : Fin (n+1) × ℤ) :=
  (cirTimeEnergy_restrictHeavy hν hr (i.2 : ℝ) hT).comp
    (cirUniformTimeEnergyPriceCoordinate hν hr hT true n i.1 i.2)

private noncomputable def cirTwoWeightTimeEnergyPricePackage (n : ℕ) :=
  @compatibleObservationPackage (X[n]) (Y[n])
    (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT false (n+1))
    (cirUniformTimeEnergyPriceNormedSpace ν₀ hr hT false (n+1))
    (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT true n)
    (cirUniformTimeEnergyPriceNormedSpace ν₀ hr hT true n)
    (Fin (n+1) × ℤ) (fun i => G[false] i.2)
    (fun i => (timeContinuousImageGraph hT (S[false,i.2])).normedAddCommGroup)
    (fun i => (timeContinuousImageGraph hT (S[false,i.2])).normedSpace)
    (completeSpace_cirUniformTimeEnergyPriceSpace ν₀ hr hT false (n+1))
    (completeSpace_cirUniformTimeEnergyPriceSpace ν₀ hr hT true n)
    (light_observation hν hr hT n) (heavy_observation hν hr hT n)

/-- The state and derivatives through order `n` agree after restricting the
heavy graph to the light measure. The light graph carries order `n+1` as well. -/
noncomputable def cirTwoWeightTimeEnergyPriceSpace (n : ℕ) :=
  @CompatibleObservationPackage.carrier (X[n]) (Y[n])
    (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT false (n+1))
    (cirUniformTimeEnergyPriceNormedSpace ν₀ hr hT false (n+1))
    (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT true n)
    (cirUniformTimeEnergyPriceNormedSpace ν₀ hr hT true n)
    (Fin (n+1) × ℤ) (fun i => G[false] i.2)
    (fun i => (timeContinuousImageGraph hT (S[false,i.2])).normedAddCommGroup)
    (fun i => (timeContinuousImageGraph hT (S[false,i.2])).normedSpace)
    (light_observation hν hr hT n) (heavy_observation hν hr hT n)
    (cirTwoWeightTimeEnergyPricePackage hν hr hT n)

set_option linter.defProp false in
/-- The compatibility of all common state and trace coordinates is a
closed constraint. The space of two-weight price jets is complete. -/
@[instance_reducible]
noncomputable def completeSpace_cirTwoWeightTimeEnergyPriceSpace (n : ℕ) :=
  @CompatibleObservationPackage.complete (X[n]) (Y[n])
    (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT false (n+1))
    (cirUniformTimeEnergyPriceNormedSpace ν₀ hr hT false (n+1))
    (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT true n)
    (cirUniformTimeEnergyPriceNormedSpace ν₀ hr hT true n)
    (Fin (n+1) × ℤ) (fun i => G[false] i.2)
    (fun i => (timeContinuousImageGraph hT (S[false,i.2])).normedAddCommGroup)
    (fun i => (timeContinuousImageGraph hT (S[false,i.2])).normedSpace)
    (light_observation hν hr hT n) (heavy_observation hν hr hT n)
    (cirTwoWeightTimeEnergyPricePackage hν hr hT n)

set_option linter.defProp false in
/-- Compatible light and heavy jets assemble with the maximum of their
uniform localization and time-energy norms. -/
noncomputable def exists_cirTwoWeightTimeEnergyPriceSpace_of_bound (n : ℕ) :=
  @CompatibleObservationPackage.assemble (X[n]) (Y[n])
    (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT false (n+1))
    (cirUniformTimeEnergyPriceNormedSpace ν₀ hr hT false (n+1))
    (cirUniformTimeEnergyPriceNormedGroup ν₀ hr hT true n)
    (cirUniformTimeEnergyPriceNormedSpace ν₀ hr hT true n)
    (Fin (n+1) × ℤ) (fun i => G[false] i.2)
    (fun i => (timeContinuousImageGraph hT (S[false,i.2])).normedAddCommGroup)
    (fun i => (timeContinuousImageGraph hT (S[false,i.2])).normedSpace)
    (light_observation hν hr hT n) (heavy_observation hν hr hT n)
    (cirTwoWeightTimeEnergyPricePackage hν hr hT n)

end DufetelleMath.MathematicalFinance
