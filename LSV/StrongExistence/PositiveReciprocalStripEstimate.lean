/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PositivePeriodicPriceSource
import LSV.StrongExistence.ReciprocalStripEstimate

/-! On positive-profile approximations the common strip estimates apply
with zero price source on the interior of a sufficiently large cell. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Interval Topology
set_option autoImplicit false

namespace LSV.PositiveFactor.Scaffold

open LSV.Heston LSV.HestonPreparation

variable {A : LocalVariance} {P : PositiveParameters}

theorem PositiveInput.periodic_reciprocal_strip_inputs
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ)) (n k : ℕ)
    (δ R β : ℝ) (hδ : 0 < δ) (hδT : δ ≤ A.T) (hR : 0 ≤ R) (hβ : 1 < β)
    (hlarge : R+1 ≤ (k : ℝ))
    (c B H : ℝ)
    (hLower : ∀ᵐ t ∂volume.restrict (Ioc δ A.T), ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      c ≤ wholeSpaceFactorIntegral ((F.coefficients n).periodicEntropyFamilyDensity A.T_pos
        1 (by norm_num) (clippedInitialLaw μ n) k) (t,x))
    (hInv : ∀ᵐ t ∂compactTimeMeasure A.T,
      let p := (F.coefficients n).periodicEntropyFamilyDensity A.T_pos 1 (by norm_num)
        (clippedInitialLaw μ n) k
      let V := originalVarianceApproximation A.T k (F.coefficients n).ell
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((V (t,z))^(-β)*p (t,z))) ≤ ENNReal.ofReal B)
    (hEnergy : (∫ t in δ..A.T, (((F.coefficients n).periodicEntropyFamily A.T_pos 1 (by norm_num)
      (clippedInitialLaw μ n)).dissipation k).timeEnergy t) ≤ H) :
    let d := F.coefficients n
    let E := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
    let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
    let L := E.limit k
    let a := driftTorusRadius k
    let M := fun w : ℝ × ℝ => g.limitConditionalMoment L.density (w.1,w.2+a)
    Nonempty (ReciprocalStripInputs (volume.restrict (Ioc δ A.T)) (-(R+1)) (-R) R (R+1)
      β M (fun _ => 0) (fun w => ENNReal.ofReal (g.q (w.1,w.2+a))) (ENNReal.ofReal c) (ENNReal.ofReal B) (ENNReal.ofReal (H/A.amin))) := by
  intro d E g L a M
  have haR : R+1 ≤ a := hlarge.trans (by
    change (k : ℝ) ≤ driftTorusRadius k
    unfold driftTorusRadius
    linarith [Nat.cast_nonneg (α := ℝ) k])
  refine d.periodic_reciprocal_strip_inputs A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) k
    δ R β hδ hδT hR hβ haR c H (ENNReal.ofReal B) hLower ?_ hEnergy (fun _ => 0) ?_
  · filter_upwards [hInv] with t hi
    refine le_of_eq_of_le (lintegral_congr (fun z => ?_)) hi
    let V := originalVarianceApproximation A.T k d.ell (t,z)
    have hV : 0 ≤ V⁻¹ := inv_nonneg.mpr (Real.exp_pos _).le
    change _ * ENNReal.ofReal |V⁻¹|^β = ENNReal.ofReal (V^(-β)*_)
    rw [Real.rpow_neg_eq_inv_rpow,abs_of_nonneg hV,
      ENNReal.ofReal_rpow_of_nonneg hV (by linarith),ENNReal.ofReal_mul (Real.rpow_nonneg hV _),mul_comm]
  · have htκ := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := δ) (b := A.T))
    filter_upwards [htκ] with t ht
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    symm
    have hq := (g.positive_q t ⟨(hδ.trans ht.1).le,ht.2⟩ (x+a)).ne'
    rw [(E.systems k).limitCovarianceMeanField_eq_raw L t (x+a) hq]
    have hI : ∀ᵐ y ∂volume.restrict (Icc 0 g.initial.Ly),
        partialX (g.coeff t).V (x+a,y)*L.density (t,(x+a,y)) = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hx₀ : |x+a-driftTorusRadius k| < (k : ℝ)+1 := by
        change |x+driftTorusRadius k-driftTorusRadius k| < _
        rw [add_sub_cancel_right]
        exact (abs_lt.mpr hx).trans_le (by linarith)
      change partialX (d.rectangleCoefficients k t).V (x+a,y)*_ = _
      rw [F.periodic_variance_interior_partialX_zero n k t (x+a) y hx₀ hy,zero_mul]
    rw [integral_congr_ae hI,integral_zero,zero_div]

end LSV.PositiveFactor.Scaffold
