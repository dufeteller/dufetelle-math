/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceTimeCoordinates
import Foundations.Analysis.UniformCommonObservationPackage
import DufetelleMath.MathematicalFinance.CIRScalarPriceObservation

/-! Closed compatibility of scalar time jets at a common price weight. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

local notation "w" => cirScalarPriceWeight
local notation "hw" => continuous_cirScalarPriceWeight
local notation "hp" => cirScalarPriceWeight_pos
local notation "μ[" j "]" => volume.withDensity (ENNReal.ofReal ∘ w j)
local notation "H[" j "]" => (Lp ℝ 2 (μ[j]) : Type)

variable {T : ℝ} (hT : 0 ≤ T) (s : ℕ)
local notation "Θ" => Icc (0 : ℝ) T
local notation "J[" j "]" => weightedScalarPriceTimeJet (hw j) (hp j) hT s

attribute [local instance] scalarPriceTimeGroup scalarPriceTimeSpace


private theorem scalarTimeCompleteAt (j : ℤ) :
    @CompleteSpace (J[j] : Type) (scalarPriceTimeGroup hT s j).toUniformSpace :=
  completeSpace_weightedScalarPriceTimeJet (hw j) (hp j) hT s

private noncomputable def cirUniformScalarPriceTimePackage :=
  @uniformCommonObservationPackage ℤ (fun j => (J[j] : Type)) C(Θ,H[0])
    (scalarPriceTimeGroup hT s) (scalarPriceTimeSpace hT s) _ _
    (scalarTimeCompleteAt hT s)
    (cirScalarPriceValueAtReference hT s) 0

/-- The order-zero trajectories agree at a common price weight.
The local weak identities determine the agreement of every spatial derivative. -/
noncomputable abbrev cirUniformScalarPriceTimeSpace :=
  (cirUniformScalarPriceTimePackage hT s).carrier

set_option linter.defProp false in
/-- The compatibility across centers is closed for the uniform norm. -/
@[instance_reducible]
noncomputable def completeSpace_cirUniformScalarPriceTimeSpace :=
  (cirUniformScalarPriceTimePackage hT s).complete

set_option linter.defProp false in
/-- Observe the shared order-zero trajectory at any center. -/
noncomputable def cirUniformScalarPriceTimeSpace_commonObservation :=
  (cirUniformScalarPriceTimePackage hT s).observe

set_option linter.defProp false in
/-- Assemble the scalar traces with the same uniform norm bound. -/
noncomputable def exists_cirUniformScalarPriceTimeSpace_of_observations :=
  (cirUniformScalarPriceTimePackage hT s).assemble

end DufetelleMath.MathematicalFinance
