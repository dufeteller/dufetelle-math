/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.WeightedScalarPriceTimeCoordinates
import Foundations.Analysis.UniformCommonObservations
import DufetelleMath.MathematicalFinance.CIRScalarPricePivotCenters

/-! Closed compatibility of scalar time jets at a common price weight. -/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

set_option autoImplicit false
set_option maxHeartbeats 1500000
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

noncomputable local instance scalarPriceTimeGroup (j : ℤ) : NormedAddCommGroup (J[j] : Type) :=
  (J[j]).normedAddCommGroup

noncomputable local instance scalarPriceTimeSpace (j : ℤ) : NormedSpace ℝ (J[j] : Type) :=
  (J[j]).normedSpace

noncomputable def cirScalarPriceValueAtReference (j : ℤ) :
    (J[j] : Type) →L[ℝ] C(Θ,H[0]) := by
  let E := weightedScalarPriceJet (hw j) (hp j) s
  let F := weightedScalarPriceJet (hw j) (hp j) (s+1)
  let C := (ContinuousLinearMap.fst ℝ C(Θ,E) (Lp (F : Type) 2 (volume.restrict (Ioc 0 T)))).comp
    (J[j]).subtypeL
  let V := (cirScalarPricePivot_changeCenter j 0).comp (weightedScalarPriceJet_coordinate (hw j) (hp j) s 0)
  exact (V.compLeftContinuous ℝ Θ).comp C

theorem cirScalarPriceValueAtReference_apply (j : ℤ) (u : J[j]) (t : Θ) :
    cirScalarPriceValueAtReference hT s j u t = cirScalarPricePivot_changeCenter j 0 ((u.val.1 t).val 0) := rfl

end DufetelleMath.MathematicalFinance
