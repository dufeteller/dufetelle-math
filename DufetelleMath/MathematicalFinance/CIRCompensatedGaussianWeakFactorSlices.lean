/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianWeakSlices

/-! Compensating and stationary gamma fluxes on arbitrary compact joint tests. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace DufetelleMath.MathematicalFinance

/-- The compensating gamma flux integrates by parts on every factor slice of a compact joint test. -/
theorem cirCompensatedGammaWeak_factorSlices {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    (hφI : tsupport φ ⊆ Prod.snd ⁻¹' Ioi 0) {g : ℝ → ℝ} (hg : Continuous g) :
    let Y (z : ℝ × ℝ) := fderiv ℝ φ z (0,1)
    cirCompensatedGammaStripIntegral ν rate (fun z => g z.1*(z.2/ν)*Y z) =
      -cirCompensatedGammaStripIntegral ν rate (fun z => g z.1*(1-z.2/(ν/rate))*φ z) := by
  intro Y
  let π := gammaPDFReal ν rate
  let F (z : ℝ × ℝ) := g z.1*(z.2/ν)*Y z
  let G (z : ℝ × ℝ) := g z.1*(1-z.2/(ν/rate))*φ z
  have hY : Continuous Y := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hYC : HasCompactSupport Y := hφC.fderiv_apply ℝ (0,1)
  have hYI : tsupport Y ⊆ Prod.snd ⁻¹' Ioi 0 := (tsupport_cirJointPartial_subset (0,1)).trans hφI
  have hFc : Continuous F := ((hg.comp continuous_fst).mul (continuous_snd.div_const _)).mul hY
  have hGc : Continuous G := ((hg.comp continuous_fst).mul (continuous_const.sub (continuous_snd.div_const _))).mul hφ.continuous
  have hFi := integrable_cirGamma_compactJointProfile hFc hYC.mul_left (tsupport_mul_subset_right.trans hYI) ν rate
  have hGi := integrable_cirGamma_compactJointProfile hGc hφC.mul_left (tsupport_mul_subset_right.trans hφI) ν rate
  change (∫ z, F z*π z.2 ∂(volume.prod (volume.restrict (Ioi 0)))) =
    -(∫ z, G z*π z.2 ∂(volume.prod (volume.restrict (Ioi 0))))
  rw [integral_prod _ hFi,integral_prod _ hGi,← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    obtain ⟨hC,hI⟩ := cirFactorSlice_compact_positive_support hφC hφI x
    have hS : ContDiff ℝ ∞ (fun y => φ (x,y)) := hφ.comp (contDiff_const.prodMk contDiff_id)
    have he := cirCompensatedGamma_factorWeakFlux hν hr hS hC hI
    have hYeq (y : ℝ) : deriv (fun z => φ (x,z)) y = Y (x,y) :=
      cirFactorSlice_deriv_eq (hφ.differentiable (by simp)) x y
    simp_rw [hYeq] at he
    have hF (y : ℝ) : F (x,y)*π y = g x*((y/ν)*π y*Y (x,y)) := by dsimp only [F]; ring
    have hG (y : ℝ) : G (x,y)*π y = g x*(((1-y/(ν/rate))*π y)*φ (x,y)) := by dsimp only [G]; ring
    change (∫ y in Ioi (0 : ℝ), F (x,y)*π y) = -(∫ y in Ioi (0 : ℝ), G (x,y)*π y)
    simp_rw [hF,hG,integral_const_mul]
    change (∫ y in Ioi (0 : ℝ), (y/ν)*π y*Y (x,y)) =
      -(∫ y in Ioi (0 : ℝ), ((1-y/(ν/rate))*π y)*φ (x,y)) at he
    rw [he,mul_neg]

/-- The stationary CIR factor generator integrates to zero on every factor slice. -/
theorem cirCompensatedGammaStationaryWeak_factorSlices {κ θ ξ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hξ : 0 < ξ)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    (hφI : tsupport φ ⊆ Prod.snd ⁻¹' Ioi 0) {g : ℝ → ℝ} (hg : Continuous g) :
    let ν := 2*κ*θ/ξ^2
    let rate := 2*κ/ξ^2
    let Y (z : ℝ × ℝ) := fderiv ℝ φ z (0,1)
    let YY (z : ℝ × ℝ) := fderiv ℝ Y z (0,1)
    (ξ^2/2)*cirCompensatedGammaStripIntegral ν rate (fun z => g z.1*z.2*YY z)+
      cirCompensatedGammaStripIntegral ν rate (fun z => g z.1*(κ*(θ-z.2))*Y z) = 0 := by
  intro ν rate Y YY
  let π := gammaPDFReal ν rate
  let F (z : ℝ × ℝ) := g z.1*z.2*YY z
  let G (z : ℝ × ℝ) := g z.1*(κ*(θ-z.2))*Y z
  have hY : ContDiff ℝ ∞ Y := (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hYY : Continuous YY := (hY.continuous_fderiv (by simp)).clm_apply continuous_const
  have hYC : HasCompactSupport Y := hφC.fderiv_apply ℝ (0,1)
  have hYYC : HasCompactSupport YY := hYC.fderiv_apply ℝ (0,1)
  have hYI : tsupport Y ⊆ Prod.snd ⁻¹' Ioi 0 := (tsupport_cirJointPartial_subset (0,1)).trans hφI
  have hYYI : tsupport YY ⊆ Prod.snd ⁻¹' Ioi 0 := (tsupport_cirJointPartial_subset (0,1)).trans hYI
  have hFc : Continuous F := ((hg.comp continuous_fst).mul continuous_snd).mul hYY
  have hGc : Continuous G := ((hg.comp continuous_fst).mul (continuous_const.mul (continuous_const.sub continuous_snd))).mul hY.continuous
  have hFi := integrable_cirGamma_compactJointProfile hFc hYYC.mul_left (tsupport_mul_subset_right.trans hYYI) ν rate
  have hGi := integrable_cirGamma_compactJointProfile hGc hYC.mul_left (tsupport_mul_subset_right.trans hYI) ν rate
  change (ξ^2/2)*(∫ z, F z*π z.2 ∂(volume.prod (volume.restrict (Ioi 0)))) +
    (∫ z, G z*π z.2 ∂(volume.prod (volume.restrict (Ioi 0)))) = 0
  rw [integral_prod _ hFi,integral_prod _ hGi,← integral_const_mul,
    ← integral_add (hFi.integral_prod_left.const_mul _) hGi.integral_prod_left]
  have he (x : ℝ) : (ξ^2/2)*(∫ y in Ioi (0 : ℝ), F (x,y)*π y)+
      (∫ y in Ioi (0 : ℝ), G (x,y)*π y) = 0 := by
    obtain ⟨hC,hI⟩ := cirFactorSlice_compact_positive_support hφC hφI x
    have hS : ContDiff ℝ ∞ (fun y => φ (x,y)) := hφ.comp (contDiff_const.prodMk contDiff_id)
    have h := cirCompensatedGamma_stationaryWeak hκ hθ hξ hS hC hI
    have hYeq : deriv (fun z => φ (x,z)) = fun y => Y (x,y) := funext fun y =>
      cirFactorSlice_deriv_eq (hφ.differentiable (by simp)) x y
    have hYYeq (y : ℝ) : deriv (fun z => Y (x,z)) y = YY (x,y) :=
      cirFactorSlice_deriv_eq (hY.differentiable (by simp)) x y
    rw [hYeq] at h
    simp_rw [hYYeq] at h
    have hF (y : ℝ) : F (x,y)*π y = g x*(y*π y*YY (x,y)) := by dsimp only [F]; ring
    have hG (y : ℝ) : G (x,y)*π y = g x*(κ*(θ-y)*π y*Y (x,y)) := by dsimp only [G]; ring
    simp_rw [hF,hG,integral_const_mul]
    have hw := congrArg (fun z : ℝ => g x*z) h
    simp only [mul_zero] at hw
    linear_combination hw
  exact (integral_congr_ae (ae_of_all _ he)).trans (by simp)

end DufetelleMath.MathematicalFinance
