/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRMovingCurrentIncrement
import DufetelleMath.MathematicalFinance.CIRSmallIncrementPhysical

/-! From scalar jet bounds to the moving current increment at every time. -/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
namespace DufetelleMath.MathematicalFinance
open DufetelleMath.Analysis

variable {T : ℝ} (hT : 0 ≤ T) {s : ℕ} (hs : 2 ≤ s)
local notation "Z" => cirScalarBochnerJetDomain hT s
local notation "F[" z "," t "]" => scalarPriceRepresentative hT hs z t
local notation "K[" z "]" => cirScalarTimeJetNorm (s := s) hT z

/-- At every time, the calibrated profiles give all three pointwise
coefficients of the frozen variation with the same tolerance. -/
noncomputable def cirMovingIncrementAt (w p : Z) {ε : ℝ}
    (hwp : max K[w] K[p] ≤ cirIncrementJetTolerance ε)
    (t : Icc (0:ℝ) T) : CIRMovingIncrementAt ε where
  p := F[w,t]
  q := F[p,t]
  hp := (F[w,t]).continuous.measurable
  hq := (F[p,t]).continuous.measurable
  hx := (contDiff_scalarPriceRepresentative hT hs w t).continuous_deriv_one.measurable
  p_bound := fun x => (scalarPriceRepresentative_pair_of_tolerance hT hs w p hwp t x).1
  q_bound := fun x => (scalarPriceRepresentative_pair_of_tolerance hT hs w p hwp t x).2.2.1
  x_bound := fun x => (scalarPriceRepresentative_pair_of_tolerance hT hs w p hwp t x).2.1

end DufetelleMath.MathematicalFinance
