/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianLaw

/-! Standard-normal coordinates for the compensated price average. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace DufetelleMath.MathematicalFinance

/-- The compensated Gaussian law is a dilation and translation of the standard normal law. -/
theorem cirCompensatedGaussian_map (v : ℝ≥0) :
    (gaussianReal 0 1).map (fun z => (v : ℝ)/2+Real.sqrt v*z) = gaussianReal ((v : ℝ)/2) v := by
  let r := Real.sqrt (v : ℝ)
  have hs : NNReal.mk (r^2) (sq_nonneg r) = v := NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) r
  simp only [mul_zero,mul_one] at h
  have hScale : (gaussianReal 0 1).map (fun z => r*z) = gaussianReal 0 v :=
    h.trans (congrArg (gaussianReal 0) hs)
  have hM : Measurable (fun z : ℝ => r*z) := (continuous_const.mul continuous_id).measurable
  have hA : Measurable (fun z : ℝ => (v : ℝ)/2+z) := (continuous_const.add continuous_id).measurable
  calc
    _ = ((gaussianReal 0 1).map (fun z => r*z)).map (fun z => (v : ℝ)/2+z) := (Measure.map_map hA hM).symm
    _ = (gaussianReal 0 v).map (fun z => (v : ℝ)/2+z) := congrArg (Measure.map _) hScale
    _ = _ := by rw [gaussianReal_map_const_add,zero_add]

/-- A continuous log-price profile averages against a single fixed probability in standard-normal coordinates. -/
theorem integral_cirCompensatedGaussian_eq {f : ℝ → ℝ} (hf : Continuous f) (v : ℝ≥0) (x : ℝ) :
    (∫ y, f (x+y) ∂gaussianReal ((v : ℝ)/2) v) =
      ∫ z, f (x+(v : ℝ)/2+Real.sqrt v*z) ∂gaussianReal 0 1 := by
  rw [← cirCompensatedGaussian_map]
  have hC : Continuous (fun z : ℝ => (v : ℝ)/2+Real.sqrt v*z) := by fun_prop
  have hF : Continuous (fun y => f (x+y)) := hf.comp (continuous_const.add continuous_id)
  exact (integral_map hC.measurable.aemeasurable hF.aestronglyMeasurable).trans
    (integral_congr_ae (ae_of_all _ (fun z => congrArg f (add_assoc x ((v : ℝ)/2) (Real.sqrt v*z)).symm)))

end DufetelleMath.MathematicalFinance
