/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPhysicalPriceCoefficientWeights
import Foundations.Analysis.BoundedBochnerTimePathCLM

/-! Lift bounded physical price coefficients without increasing the envelope. -/

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "B₀" => (Lp ℝ ⊤ w : Type)
local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "Θ" => Icc (0 : ℝ) T

/-- The factor-constant price lift has a common norm bound at either
weight and any price center. -/
theorem norm_cirPriceCoefficientLiftWeight_le : ‖cirPriceCoefficientLiftWeight hν hr j heavy‖ ≤ 1 := by
  unfold cirPriceCoefficientLiftWeight
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Forming its time Bochner class retains the original uniform price
coefficient budget at either weight. -/
theorem norm_cirBochnerPriceCoefficientWeight_le (hT : 0 ≤ T) (b : C(Θ,B₀)) :
    ‖cirBochnerPriceCoefficientWeight hν hr j heavy hT b‖ ≤ ‖b‖ := by
  let L := cirPriceCoefficientLiftWeight hν hr j heavy
  let p : C(Θ,B) := ⟨fun t => L (b t),L.continuous.comp b.continuous⟩
  have hp (t : Θ) : ‖p t‖ ≤ ‖b‖ :=
    ((L.le_of_opNorm_le (norm_cirPriceCoefficientLiftWeight_le hν hr j heavy) (b t)).trans_eq (one_mul _)).trans
      (ContinuousMap.norm_coe_le_norm b t)
  exact (norm_boundedBochnerTimePath_le hT p).trans ((ContinuousMap.norm_le _ (norm_nonneg b)).mpr hp)

end DufetelleMath.MathematicalFinance
