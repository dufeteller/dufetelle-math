/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGammaCompactSlices

/-! Weak equations on arbitrary compact joint tests by price and factor slicing. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 1950000

namespace DufetelleMath.MathematicalFinance

/-- The factor-gamma weighted functional on the physical price-factor strip. -/
noncomputable def cirCompensatedGammaStripIntegral (ν rate : ℝ) (F : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z, F z*gammaPDFReal ν rate z.2 ∂(volume.prod (volume.restrict (Ioi 0)))

/-- Compact joint tests can be integrated first in price in the compensated heat equation.
The factor weight is allowed to be any continuous function. -/
theorem cirCompensatedGaussianWeak_priceSlices {a b ν rate t : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (ht : 0 < t)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    (hφI : tsupport φ ⊆ Prod.snd ⁻¹' Ioi 0) {g : ℝ → ℝ} (hg : Continuous g) :
    let q := cirGaussianCompensatedPriceDensityAt a b t
    let J := cirGaussianCompensatedPriceCurrent a b t
    let qT (x : ℝ) := deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s x) t
    let X (z : ℝ × ℝ) := fderiv ℝ φ z (1,0)
    let XX (z : ℝ × ℝ) := fderiv ℝ X z (1,0)
    (cirCompensatedGammaStripIntegral ν rate (fun z => qT z.1*φ z*g z.2) =
      -cirCompensatedGammaStripIntegral ν rate (fun z => J z.1*X z*g z.2)) ∧
    (cirCompensatedGammaStripIntegral ν rate (fun z => qT z.1*φ z*g z.2) =
      (a/2)*cirCompensatedGammaStripIntegral ν rate (fun z => q z.1*(XX z-X z)*g z.2)) := by
  intro q J qT X XX
  let v := (a*t).toNNReal
  let P := gaussianReal ((v : ℝ)/2) v
  have hq : ContDiff ℝ ∞ q := contDiff_cirConvolvedStationaryPriceDensity hb P
  have hqd : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.mp hq).2
  have hJ : ContDiff ℝ ∞ J := (hq.add hqd).const_smul (a/2)
  have hQT (x : ℝ) : qT x = deriv J x :=
    (hasDerivAt_cirGaussianCompensatedPriceDensityAt_current ha hb ht x).2.deriv
  have hqT : Continuous qT := by
    rw [funext hQT]
    exact hJ.continuous_deriv (by simp)
  have hX : ContDiff ℝ ∞ X := (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hXX : Continuous XX := (hX.continuous_fderiv (by simp)).clm_apply continuous_const
  have hXC : HasCompactSupport X := hφC.fderiv_apply ℝ (1,0)
  have hXXC : HasCompactSupport XX := hXC.fderiv_apply ℝ (1,0)
  have hXI : tsupport X ⊆ Prod.snd ⁻¹' Ioi 0 := (tsupport_cirJointPartial_subset (1,0)).trans hφI
  have hXXI : tsupport XX ⊆ Prod.snd ⁻¹' Ioi 0 := (tsupport_cirJointPartial_subset (1,0)).trans hXI
  let F (z : ℝ × ℝ) := qT z.1*φ z*g z.2
  let G (z : ℝ × ℝ) := J z.1*X z*g z.2
  let H (z : ℝ × ℝ) := q z.1*(XX z-X z)*g z.2
  let π := gammaPDFReal ν rate
  have hFi : Integrable (fun z => F z*π z.2) (volume.prod (volume.restrict (Ioi 0))) :=
    integrable_cirGamma_compactJointProfile (((hqT.comp continuous_fst).mul hφ.continuous).mul (hg.comp continuous_snd))
      hφC.mul_left.mul_right ((tsupport_mul_subset_left.trans tsupport_mul_subset_right).trans hφI) ν rate
  have hGi : Integrable (fun z => G z*π z.2) (volume.prod (volume.restrict (Ioi 0))) :=
    integrable_cirGamma_compactJointProfile (((hJ.continuous.comp continuous_fst).mul hX.continuous).mul (hg.comp continuous_snd))
      hXC.mul_left.mul_right ((tsupport_mul_subset_left.trans tsupport_mul_subset_right).trans hXI) ν rate
  have hHi : Integrable (fun z => H z*π z.2) (volume.prod (volume.restrict (Ioi 0))) := by
    apply integrable_cirGamma_compactJointProfile (((hq.continuous.comp continuous_fst).mul
      (hXX.sub hX.continuous)).mul (hg.comp continuous_snd)) (hXXC.sub hXC).mul_left.mul_right _ ν rate
    trans tsupport (XX-X)
    · exact tsupport_mul_subset_left.trans tsupport_mul_subset_right
    · apply (closure_minimal _ (isClosed_tsupport X)).trans hXI
      intro z hz
      by_contra hn
      apply hz
      change XX z-X z = 0
      have hz₀ : X z = 0 := image_eq_zero_of_notMem_tsupport hn
      have hz₁ : XX z = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hn (tsupport_cirJointPartial_subset (1,0) h))
      rw [hz₀,hz₁,sub_zero]
  have hφx (y : ℝ) : ContDiff ℝ (1+1) (fun x => φ (x,y)) :=
    (hφ.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hXeq (x y : ℝ) : deriv (fun z => φ (z,y)) x = X (x,y) :=
    cirPriceSlice_deriv_eq (hφ.differentiable (by simp)) x y
  have hXXeq (x y : ℝ) : deriv (deriv (fun z => φ (z,y))) x = XX (x,y) := by
    rw [show deriv (fun z => φ (z,y)) = fun z => X (z,y) from funext (fun z => hXeq z y)]
    exact cirPriceSlice_deriv_eq (hX.differentiable (by simp)) x y
  have hFfactor (y : ℝ) : (∫ x, F (x,y)*π y) = (∫ x, qT x*φ (x,y))*(g y*π y) := by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ (fun x => by dsimp only [F]; ring))
  have hGfactor (y : ℝ) : (∫ x, G (x,y)*π y) = (∫ x, J x*X (x,y))*(g y*π y) := by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ (fun x => by dsimp only [G]; ring))
  have hHfactor (y : ℝ) : (∫ x, H (x,y)*π y) = (∫ x, q x*(XX (x,y)-X (x,y)))*(g y*π y) := by
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ (fun x => by dsimp only [H]; ring))
  have he₁ (y : ℝ) : (∫ x, F (x,y)*π y) = -(∫ x, G (x,y)*π y) := by
    have he := cirGaussianCompensatedPriceDensityAt_weakCurrent ha hb ht ((hφx y).of_le (by norm_num))
      (hasCompactSupport_cirPriceSlice hφC y)
    simp only [hXeq] at he
    rw [hFfactor,hGfactor]
    exact (congrArg (fun z : ℝ => z*(g y*π y)) he).trans (neg_mul ..)
  have he₂ (y : ℝ) : (∫ x, F (x,y)*π y) = (a/2)*(∫ x, H (x,y)*π y) := by
    have he := cirGaussianCompensatedPriceDensityAt_weakHeat ha hb ht (hφx y) (hasCompactSupport_cirPriceSlice hφC y)
    simp only [hXXeq,hXeq] at he
    rw [hFfactor,hHfactor]
    exact (congrArg (fun z : ℝ => z*(g y*π y)) he).trans (mul_assoc ..)
  constructor
  · change (∫ z, F z*π z.2 ∂(volume.prod (volume.restrict (Ioi 0)))) =
      -(∫ z, G z*π z.2 ∂(volume.prod (volume.restrict (Ioi 0))))
    rw [integral_prod_symm _ hFi,integral_prod_symm _ hGi]
    simp_rw [he₁,integral_neg]
  · change (∫ z, F z*π z.2 ∂(volume.prod (volume.restrict (Ioi 0)))) =
      (a/2)*(∫ z, H z*π z.2 ∂(volume.prod (volume.restrict (Ioi 0))))
    rw [integral_prod_symm _ hFi,integral_prod_symm _ hHi]
    simp_rw [he₂,integral_const_mul]

end DufetelleMath.MathematicalFinance
