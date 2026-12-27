/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFluxWeightRestriction
import Foundations.Analysis.CompatibleObservationPackage

/-! A common space of physical normalized flux jets for the two-weight CIR inverse. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

private theorem observePairedSource {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ι : Type*} {Z : ι → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    [CompleteSpace X] [CompleteSpace Y] (f : ∀ i, X →L[ℝ] Z i) (g : ∀ i, Y →L[ℝ] Z i)
    (P : CompatibleObservationPackage f g) (hp : P = compatibleObservationPackage f g)
    (S : Submodule ℝ (X × Y)) (h : S = P.carrier)
    (u : S) (i : ι) : g i u.val.2 = f i u.val.1 := by
  subst S
  subst P
  exact ((mem_compatibleObservationPairs_iff f g u.val).mp u.prop i).symm

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) false)]
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) true)]

local notation "ν₀" => lt_trans zero_lt_one hν
local notation "P[" b "," n "]" => cirUniformFluxPriceSpace (T := T) ν₀ hr b n
local notation "X[" n "]" => (P[false,n+1] : Type)
local notation "Y[" n "]" => (P[true,n] : Type)
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H" => fun j : ℤ => Lp ℝ 2 (cirEnergyMeasure ν rate (j : ℝ) false)
local notation "F" => fun j : ℤ => Lp (H j × H j) 2 τ

private noncomputable def light_flux_observation (n : ℕ) (i : Fin (n+1) × ℤ) :=
  cirUniformFluxPriceCoordinate (T := T) ν₀ hr false (n+1) i.1.castSucc i.2

private noncomputable def heavy_flux_observation (n : ℕ) (i : Fin (n+1) × ℤ) :=
  (cirBochnerFluxData_restrictHeavy hν hr (i.2 : ℝ)).comp
    (cirUniformFluxPriceCoordinate (T := T) ν₀ hr true n i.1 i.2)

private noncomputable def cirTwoWeightFluxPricePackage (n : ℕ) :=
  @compatibleObservationPackage (X[n]) (Y[n]) (P[false,n+1]).normedAddCommGroup
    (P[false,n+1]).normedSpace (P[true,n]).normedAddCommGroup (P[true,n]).normedSpace
    (Fin (n+1) × ℤ) (fun i => F i.2) _ _
    (completeSpace_cirUniformFluxPriceSpace (T := T) ν₀ hr false (n+1))
    (completeSpace_cirUniformFluxPriceSpace (T := T) ν₀ hr true n)
    (light_flux_observation (T := T) hν hr n) (heavy_flux_observation (T := T) hν hr n)

/-- The two raw flux components agree at both weights through order `n`.
The light data also carry one further price derivative. -/
noncomputable def cirTwoWeightFluxPriceSpace (n : ℕ) :=
  (cirTwoWeightFluxPricePackage (T := T) hν hr n).carrier

set_option linter.defProp false in
/-- The reinforced source space is complete in the uniform product norm. -/
@[instance_reducible]
noncomputable def completeSpace_cirTwoWeightFluxPriceSpace (n : ℕ) :=
  (cirTwoWeightFluxPricePackage (T := T) hν hr n).complete

set_option linter.defProp false in
/-- Assemble the common source from compatible light and heavy flux jets. -/
noncomputable def exists_cirTwoWeightFluxPriceSpace_of_bound (n : ℕ) :=
  (cirTwoWeightFluxPricePackage (T := T) hν hr n).assemble

set_option linter.defProp false in
/-- Every common jet order agrees through the two native flux observations. -/
noncomputable def cirTwoWeightFluxPriceSpace_observe (n : ℕ) :=
  @observePairedSource (X[n]) (Y[n]) (P[false,n+1]).normedAddCommGroup
    (P[false,n+1]).normedSpace (P[true,n]).normedAddCommGroup (P[true,n]).normedSpace
    (Fin (n+1) × ℤ) (fun i => F i.2) _ _
    (completeSpace_cirUniformFluxPriceSpace (T := T) ν₀ hr false (n+1))
    (completeSpace_cirUniformFluxPriceSpace (T := T) ν₀ hr true n)
    (light_flux_observation (T := T) hν hr n) (heavy_flux_observation (T := T) hν hr n)
    (cirTwoWeightFluxPricePackage (T := T) hν hr n) rfl
    (cirTwoWeightFluxPriceSpace (T := T) hν hr n) rfl

end DufetelleMath.MathematicalFinance
