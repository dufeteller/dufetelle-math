/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV
import LSV.Corollaries

#check LSV.OriginalLSVCoefficientValues.calibrated_weak_existence
#check LSV.PositiveFactor.positive_factor_calibrated_weak_existence_core
#check LSV.Heston.heston_calibrated_weak_existence
#check LSV.Interval.calibrated_weak_existence
#check LSV.Interval.Corollaries.real_calibrated_weak_existence
#check LSV.Interval.Corollaries.positive_factor_calibrated_weak_existence
#check LSV.Interval.Corollaries.heston_calibrated_weak_existence

open LSV.Interval LSV.Interval.Corollaries MeasureTheory Set

example (H : HestonData) (p : Cylinder → ℝ) (t x y : ℝ) :
    H.model.effective p ((t,x),y) = H.a (t,x)*y / H.model.denominator p (t,x) := rfl
example (H : HestonData) (t x y : ℝ) :
    H.model.b (t,x,y) = H.κ t * (H.θ t - y) ∧
    H.model.eta (t,x,y) = H.ξ t * Real.sqrt y ∧
    H.model.rho (t,x,y) = H.ρ t := ⟨rfl,rfl,rfl⟩
