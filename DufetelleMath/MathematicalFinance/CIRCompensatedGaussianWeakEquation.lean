/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianWeakFactorSlices

/-! The compensated CIR reference satisfies the full compactly tested weak forward equation. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2050000

namespace DufetelleMath.MathematicalFinance

/-- The compensated physical product reference satisfies the weak forward equation against
arbitrary compact smooth tests supported in the positive factor strip. -/
theorem cirCompensatedGaussianProduct_weakEquation {a b κ θ ξ t : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b) (hκ : 0 < κ) (hθ : 0 < θ) (hξ : 0 < ξ) (ht : 0 < t)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφC : HasCompactSupport φ)
    (hφI : tsupport φ ⊆ Prod.snd ⁻¹' Ioi 0) :
    let ν := 2*κ*θ/ξ^2
    let rate := 2*κ/ξ^2
    let I := cirCompensatedGammaStripIntegral ν rate
    let q := cirGaussianCompensatedPriceDensityAt a b t
    let J := cirGaussianCompensatedPriceCurrent a b t
    let qT (x : ℝ) := deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s x) t
    let X (z : ℝ × ℝ) := fderiv ℝ φ z (1,0)
    let Y (z : ℝ × ℝ) := fderiv ℝ φ z (0,1)
    let XX (z : ℝ × ℝ) := fderiv ℝ X z (1,0)
    let XY (z : ℝ × ℝ) := fderiv ℝ X z (0,1)
    let YY (z : ℝ × ℝ) := fderiv ℝ Y z (0,1)
    I (fun z => qT z.1*φ z) =
      (a/2)*I (fun z => q z.1*(XX z-X z)*(z.2/θ))+
      I (fun z => q z.1*(κ*(θ-z.2))*Y z)+(ξ^2/2)*I (fun z => q z.1*z.2*YY z)+
      I (fun z => J z.1*(z.2/ν)*XY z) := by
  intro ν rate I q J qT X Y XX XY YY
  have hν : 0 < ν := by dsimp only [ν]; positivity
  have hr : 0 < rate := by dsimp only [rate]; positivity
  have hMean : ν/rate = θ := by dsimp only [ν,rate]; field_simp
  let v := (a*t).toNNReal
  let P := gaussianReal ((v : ℝ)/2) v
  have hq : ContDiff ℝ ∞ q := contDiff_cirConvolvedStationaryPriceDensity hb P
  have hJ : ContDiff ℝ ∞ J := (hq.add (contDiff_infty_iff_deriv.mp hq).2).const_smul (a/2)
  have hX : ContDiff ℝ ∞ X := (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have hXC : HasCompactSupport X := hφC.fderiv_apply ℝ (1,0)
  have hXI : tsupport X ⊆ Prod.snd ⁻¹' Ioi 0 := (tsupport_cirJointPartial_subset (1,0)).trans hφI
  have hM : Continuous (fun y : ℝ => y/θ) := continuous_id.div_const θ
  have hW : I (fun z => qT z.1*φ z) = -I (fun z => J z.1*X z) := by
    have h := (cirCompensatedGaussianWeak_priceSlices (ν := ν) (rate := rate) ha hb ht hφ hφC hφI
      (g := fun _ => (1 : ℝ)) continuous_const).1
    simpa only [mul_one] using h
  have hPrice := cirCompensatedGaussianWeak_priceSlices (ν := ν) (rate := rate) ha hb ht hφ hφC hφI hM
  have hMixed : I (fun z => J z.1*(z.2/ν)*XY z) =
      -I (fun z => J z.1*(1-z.2/θ)*X z) := by
    have h := cirCompensatedGammaWeak_factorSlices hν hr hX hXC hXI hJ.continuous
    rw [hMean] at h
    exact h
  have hFactor := cirCompensatedGammaStationaryWeak_factorSlices hκ hθ hξ hφ hφC hφI hq.continuous
  let F (z : ℝ × ℝ) := J z.1*X z*(z.2/θ)
  let G (z : ℝ × ℝ) := J z.1*(1-z.2/θ)*X z
  have hFi := integrable_cirGamma_compactJointProfile (f := F)
    (((hJ.continuous.comp continuous_fst).mul hX.continuous).mul (hM.comp continuous_snd))
    hXC.mul_left.mul_right ((tsupport_mul_subset_left.trans tsupport_mul_subset_right).trans hXI) ν rate
  have hGi := integrable_cirGamma_compactJointProfile (f := G)
    (((hJ.continuous.comp continuous_fst).mul ((show Continuous (fun _ : ℝ × ℝ => (1 : ℝ)) from continuous_const).sub (hM.comp continuous_snd))).mul hX.continuous)
    hXC.mul_left (tsupport_mul_subset_right.trans hXI) ν rate
  have hSplit : I (fun z => J z.1*X z) = I F+I G := by
    change (∫ z, (J z.1*X z)*gammaPDFReal ν rate z.2 ∂(volume.prod (volume.restrict (Ioi 0)))) =
      (∫ z, F z*gammaPDFReal ν rate z.2 ∂(volume.prod (volume.restrict (Ioi 0))))+
      ∫ z, G z*gammaPDFReal ν rate z.2 ∂(volume.prod (volume.restrict (Ioi 0)))
    rw [← integral_add hFi hGi]
    exact integral_congr_ae (ae_of_all _ (fun z => by dsimp only [F,G,Pi.add_apply]; ring))
  have h₁ : I (fun z => qT z.1*φ z*(z.2/θ)) = -I F := hPrice.1
  have h₂ : I (fun z => qT z.1*φ z*(z.2/θ)) =
    (a/2)*I (fun z => q z.1*(XX z-X z)*(z.2/θ)) := hPrice.2
  have h₃ : (ξ^2/2)*I (fun z => q z.1*z.2*YY z)+I (fun z => q z.1*(κ*(θ-z.2))*Y z) = 0 := hFactor
  have h₄ : I (fun z => J z.1*(z.2/ν)*XY z) = -I G := hMixed
  linarith only [hW,hSplit,h₁,h₂,h₃,h₄]

end DufetelleMath.MathematicalFinance
