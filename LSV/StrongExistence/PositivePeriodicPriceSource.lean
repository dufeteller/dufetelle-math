/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.StrongExistence.PositivePeriodicDiagonal
import LSV.StrongExistence.CenteredPeriodicMomentIdentity

/-! The auxiliary price cutoff can alter a price-independent variance
near the seam. It is constant on every fixed price interval for all
sufficiently large indices, so the price source vanishes there. -/

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Convolution Topology
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LSV

/-- Smoothing a field independent of the price keeps that independence. -/
theorem coefficientSpaceMollify_price_independent
    (n : ℕ) (f : CoefficientSpace → ℝ)
    (hf : ∀ t x x' y, f (t,(x,y)) = f (t,(x',y))) (t x x' y : ℝ) :
    coefficientSpaceMollify n f (t,(x,y)) = coefficientSpaceMollify n f (t,(x',y)) := by
  unfold coefficientSpaceMollify MeasureTheory.convolution
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    change coefficientSpaceKernel n z • f (t-z.1,(x-z.2.1,y-z.2.2)) =
      coefficientSpaceKernel n z • f (t-z.1,(x'-z.2.1,y-z.2.2))
    rw [hf (t-z.1) (x-z.2.1) (x'-z.2.1) (y-z.2.2)])

namespace PositiveFactor.Scaffold

open LSV.Heston

variable {A : LocalVariance} {P : PositiveParameters}

theorem PositiveInput.periodic_variance_interior_price_constant
    (F : PositiveInput A P) (n k : ℕ) (t x x' y : ℝ)
    (hx : |x| ≤ (k : ℝ)+1) (hx' : |x'| ≤ (k : ℝ)+1) (hy : |y| ≤ driftTorusRadius k) :
    originalVarianceApproximation A.T k (F.coefficients n).ell (t,(x,y)) =
      originalVarianceApproximation A.T k (F.coefficients n).ell (t,(x',y)) := by
  let f := extendedSpaceTimeCoefficient A.T (F.coefficients n).ell
  have hf (s u v z : ℝ) : f (s,(u,z)) = f (s,(v,z)) := rfl
  have hK : (k : ℝ)+1 ≤ driftTorusRadius k := by unfold driftTorusRadius; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hcut (z : ℝ) (hz : |z| ≤ (k : ℝ)+1) : coefficientFactorCutoff k z = 1 := by
    apply (coefficientFactorCutoff k).one_of_mem_closedBall
    simpa [coefficientFactorCutoff,Metric.mem_closedBall,Real.norm_eq_abs] using hz
  change Real.exp (periodicSpaceTimeCoefficient k f (t,(x,y))) =
    Real.exp (periodicSpaceTimeCoefficient k f (t,(x',y)))
  rw [periodicSpaceTimeCoefficient_centered_value k f _ (hx.trans hK) hy,
    periodicSpaceTimeCoefficient_centered_value k f _ (hx'.trans hK) hy,
    hcut x hx,hcut x' hx',one_mul,
    coefficientSpaceMollify_price_independent k f hf t x x' y]

/-- Every factor coordinate in the actual cell has zero price source
on the interior price strip once that strip is inside the flat cutoff. -/
theorem PositiveInput.periodic_variance_interior_partialX_zero
    (F : PositiveInput A P) (n k : ℕ) (t x y : ℝ)
    (hx : |x-driftTorusRadius k| < (k : ℝ)+1)
    (hy : y ∈ Icc 0 (2*driftTorusRadius k)) :
    partialX ((F.coefficients n).rectangleCoefficients k t).V (x,y) = 0 := by
  let R := driftTorusRadius k
  have hY : |y-R| ≤ R := abs_le.mpr ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
  let u := fun z => originalVarianceApproximation A.T k (F.coefficients n).ell (t,(z-R,y-R))
  have hnear : u =ᶠ[𝓝 x] fun _ => u x := by
    filter_upwards [((continuous_id.sub continuous_const).abs : Continuous (fun z : ℝ => |z-R|)).continuousAt.eventually
      (gt_mem_nhds hx)] with z hz
    exact F.periodic_variance_interior_price_constant n k t (z-R) (x-R) (y-R)
      hz.le hx.le hY
  let C := (F.coefficients n).rectangleCoefficients k t
  have he : (fun z => C.V (z,y)) = u := by
    funext z
    dsimp only [C,u]
    rw [((F.coefficients n).rectangleCoefficients_identification k t).2.2.2.1,
      ((F.coefficients n).periodicCoefficients_identification k t).2.2.2.2.2.1]
    rfl
  have hD := smooth_slice_derivative_x C.V C.sV x y
  rw [he] at hD
  change partialX C.V (x,y) = 0
  rw [← hD.deriv,hnear.deriv_eq,deriv_const]

/-- On a fixed compact price interval the weak derivative of the positive
approximation contains only the centered contribution. The claim is for
the actual approximate variance, with its price cutoff accounted for. -/
theorem PositiveInput.periodic_centered_moment_local_weak_without_source
    (F : PositiveInput A P) (μ : ProbabilityMeasure (ℝ × ℝ))
    (n k : ℕ) {R : ℝ} (hR : R ≤ (k : ℝ)+1) :
    let d := F.coefficients n
    let E := d.periodicEntropyFamily A.T_pos 1 (by norm_num) (clippedInitialLaw μ n)
    let g := d.classicalScalarCurve A.T_pos k 1 (by norm_num) (clippedInitialLaw μ n)
    let S := E.systems k
    let L := E.limit k
    let p := d.periodicEntropyFamilyDensity A.T_pos 1 (by norm_num) (clippedInitialLaw μ n) k
    let V := originalVarianceApproximation A.T k d.ell
    let a := driftTorusRadius k
    ∀ D : ℝ × (ℝ × ℝ) → ℝ,
      HasPeriodicSpaceTimeWeakDerivative g.T g.initial.Lx g.initial.Ly L.density D (1,0) →
      ∀ᵐ t ∂activeTimeMeasure A.T,
      HasWeakScalarDerivativeOnInterval
        (fun x => wholeSpaceFactorIntegral (fun w => V w*p w) (t,x) / wholeSpaceFactorIntegral p (t,x))
        (fun x => g.limitConditionalMoment L.density (t,x+a) *
          (S.rawPriceDerivativeMean L D (t,x+a) - g.qx (t,x+a)/g.q (t,x+a))) (-R) R := by
  intro d E g S L p V a D hD
  have ha : R ≤ a := hR.trans (by
    change (k : ℝ)+1 ≤ driftTorusRadius k
    unfold driftTorusRadius
    linarith [Nat.cast_nonneg (α := ℝ) k])
  have hw := d.periodicEntropyFamily_centered_moment_local_weak A.T_pos
    1 (by norm_num) (clippedInitialLaw μ n) k (neg_le_neg ha) ha D hD
  filter_upwards [hw,ae_restrict_mem measurableSet_Ioc] with t hw ht
  apply hw.congr Filter.EventuallyEq.rfl
  filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := -R) (b := R))] with x hx
  have hq := (g.positive_q t (Ioc_subset_Icc_self ht) (x+a)).ne'
  have he : S.limitCovarianceMeanField L (t,x+a) = 0 := by
    rw [S.limitCovarianceMeanField_eq_raw L t (x+a) hq]
    have hZ : (∫ y in Icc 0 g.initial.Ly,
        partialX (g.coeff t).V (x+a,y)*L.density (t,(x+a,y))) = 0 := by
      have hh : ∀ᵐ y ∂volume.restrict (Icc 0 g.initial.Ly),
          partialX (g.coeff t).V (x+a,y)*L.density (t,(x+a,y)) = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        have hx₀ : |x+a-driftTorusRadius k| < (k : ℝ)+1 := by
          change |x+driftTorusRadius k-driftTorusRadius k| < _
          rw [add_sub_cancel_right]
          exact (abs_lt.mpr hx).trans_le hR
        have hY : y ∈ Icc 0 (2*driftTorusRadius k) := hy
        change partialX (d.rectangleCoefficients k t).V (x+a,y)*_ = _
        rw [F.periodic_variance_interior_partialX_zero n k t (x+a) y hx₀ hY,zero_mul]
      rw [integral_congr_ae hh,integral_zero]
    rw [hZ,zero_div]
  rw [he,add_zero]

end PositiveFactor.Scaffold
end LSV
