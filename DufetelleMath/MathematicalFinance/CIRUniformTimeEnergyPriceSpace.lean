/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyCoordinates
import Foundations.Analysis.WeakFiniteJetPackage

/-! Complete weak price jets in the actual uniformly localized CIR time-energy space. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirUniformTimePriceSpaceEnergyGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirUniformTimePriceSpaceEnergySpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 0 < ν) (hr : 0 < rate) (hT : 0 ≤ T) (heavy : Bool)
  [∀ j : ℤ, IsLocallyFiniteMeasure (cirEnergyMeasure ν rate (j : ℝ) heavy)]

local notation "τ" => volume.restrict (Ioc 0 T)
local notation "K" => cirUniformTimeEnergyFamily hν hr hT heavy
local notation "X" => (K : Type)
local notation "F" => (Lp ℝ 2 τ : Type)
local notation "C" => ℤ × cirInteriorTests
local notation "E" => cirUniformTimeEnergyPriceTest hν hr hT heavy
local notation "D" => cirUniformTimeEnergyWeakDerivativeTest hν hr hT heavy

noncomputable local instance cirUniformTimePriceSpaceGroup : NormedAddCommGroup X := (K).normedAddCommGroup
noncomputable local instance cirUniformTimePriceSpaceNormedSpace : NormedSpace ℝ X := (K).normedSpace

private noncomputable def cirUniformTimeEnergyPricePackage (n : ℕ) :=
  @weakFiniteJetPackage C X F (K).normedAddCommGroup (K).normedSpace _ _
    (completeSpace_cirUniformTimeEnergyFamily hν hr hT heavy) n E D

/-- The order-zero state and its finite weak price jet each carry a
continuous pivot in every compatible price band. -/
noncomputable def cirUniformTimeEnergyPriceSpace (n : ℕ) :=
  (cirUniformTimeEnergyPricePackage hν hr hT heavy n).carrier

/-- The normed group of the physical time-energy price jet. -/
noncomputable def cirUniformTimeEnergyPriceNormedGroup (n : ℕ) :=
  (cirUniformTimeEnergyPricePackage hν hr hT heavy n).normedGroup

/-- The scalar action of the physical time-energy price jet. -/
noncomputable def cirUniformTimeEnergyPriceNormedSpace (n : ℕ) :=
  (cirUniformTimeEnergyPricePackage hν hr hT heavy n).normedSpace

/-- Evaluate a fixed-order derivative of the compatible time-energy jet. -/
noncomputable def cirUniformTimeEnergyPriceEval (n : ℕ) (k : Fin (n+1)) :=
  (cirUniformTimeEnergyPricePackage hν hr hT heavy n).evalCLM k

set_option linter.defProp false in
/-- The physical weak price tests impose closed constraints at every order,
so the uniformly local time-energy price space is complete. -/
@[instance_reducible]
noncomputable def completeSpace_cirUniformTimeEnergyPriceSpace (n : ℕ) :=
  (cirUniformTimeEnergyPricePackage hν hr hT heavy n).complete

set_option linter.defProp false in
/-- Compatibility of all the consecutive weak price test identities
assembles a uniformly bounded price jet in the complete physical space. -/
noncomputable def exists_cirUniformTimeEnergyPriceSpace_of_bound (n : ℕ) :=
  (cirUniformTimeEnergyPricePackage hν hr hT heavy n).assemble

end DufetelleMath.MathematicalFinance
