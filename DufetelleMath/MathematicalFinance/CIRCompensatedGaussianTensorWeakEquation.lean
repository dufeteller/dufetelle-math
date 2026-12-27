/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCompensatedGammaWeakFactor
import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianWeakPriceEquation

/-! The compensated reference solves the forward equation on compact tensor tests. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace DufetelleMath.MathematicalFinance

/-- The compensated physical reference satisfies the price, factor and crossed contributions
of the weak forward equation on products of compact smooth price and interior factor tests. -/
theorem cirCompensatedGaussianProduct_tensorWeakEquation {a b κ θ ξ t : ℝ}
    (ha : 0 < a) (hb : 1 ≤ b) (hκ : 0 < κ) (hθ : 0 < θ) (hξ : 0 < ξ) (ht : 0 < t)
    {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ (1+1) φ) (hφC : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hψC : HasCompactSupport ψ) (hψI : tsupport ψ ⊆ Ioi 0) :
    let ν := 2*κ*θ/ξ^2
    let rate := 2*κ/ξ^2
    let q := cirGaussianCompensatedPriceDensityAt a b t
    let π := gammaPDFReal ν rate
    let J := cirGaussianCompensatedPriceCurrent a b t
    let qT (x : ℝ) := deriv (fun s => cirGaussianCompensatedPriceDensityAt a b s x) t
    (∫ x, qT x*φ x)*(∫ y in Ioi (0 : ℝ), π y*ψ y) =
      ((a/2)*∫ x, q x*(deriv (deriv φ) x-deriv φ x))*(∫ y in Ioi (0 : ℝ), (y/θ)*π y*ψ y)+
      (∫ x, q x*φ x)*((ξ^2/2)*(∫ y in Ioi (0 : ℝ), y*π y*deriv (deriv ψ) y)+
        ∫ y in Ioi (0 : ℝ), κ*(θ-y)*π y*deriv ψ y)+
      (∫ x, J x*deriv φ x)*(∫ y in Ioi (0 : ℝ), (y/ν)*π y*deriv ψ y) := by
  intro ν rate q π J qT
  have hν : 0 < ν := by dsimp only [ν]; positivity
  have hr : 0 < rate := by dsimp only [rate]; positivity
  have hMean : ν/rate = θ := by dsimp only [ν,rate]; field_simp
  have hOp : (∫ x, qT x*φ x) = (a/2)*∫ x, q x*(deriv (deriv φ) x-deriv φ x) :=
    cirGaussianCompensatedPriceDensityAt_weakHeat ha hb ht hφ hφC
  have hCurrent : (∫ x, qT x*φ x) = -(∫ x, J x*deriv φ x) :=
    cirGaussianCompensatedPriceDensityAt_weakCurrent ha hb ht (hφ.of_le (by norm_num)) hφC
  have hMixed : (∫ y in Ioi (0 : ℝ), (y/ν)*π y*deriv ψ y) =
      -(∫ y in Ioi (0 : ℝ), ((1-y/θ)*π y)*ψ y) := by
    have h := cirCompensatedGamma_factorWeakFlux hν hr hψ hψC hψI
    rw [hMean] at h
    exact h
  have hFactor : (ξ^2/2)*(∫ y in Ioi (0 : ℝ), y*π y*deriv (deriv ψ) y)+
      ∫ y in Ioi (0 : ℝ), κ*(θ-y)*π y*deriv ψ y = 0 :=
    cirCompensatedGamma_stationaryWeak hκ hθ hξ hψ hψC hψI
  have hI₀ : IntegrableOn (fun y => π y*ψ y) (Ioi 0) := by
    obtain ⟨h,hC,_⟩ := cirGamma_compactProfile_smooth ν rate ψ hψ hψC hψI
    simpa only [π,mul_comm (gammaPDFReal ν rate _)] using
      (h.continuous.integrable_of_hasCompactSupport hC).integrableOn
  have hI₁ : IntegrableOn (fun y => y/θ*π y*ψ y) (Ioi 0) := by
    let f (y : ℝ) := y/θ*ψ y
    have hf : ContDiff ℝ ∞ f := (contDiff_id.div_const θ).mul hψ
    have hS : tsupport f ⊆ Ioi 0 := tsupport_mul_subset_right.trans hψI
    obtain ⟨h,hC,_⟩ := cirGamma_compactProfile_smooth ν rate f hf hψC.mul_left hS
    refine (h.continuous.integrable_of_hasCompactSupport hC).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro y _
    dsimp only [f,π]
    ring
  have hCut (y : ℝ) : ((1-y/θ)*π y)*ψ y = π y*ψ y-(y/θ)*π y*ψ y := by ring
  rw [hFactor,mul_zero,add_zero,← hOp,hMixed]
  simp_rw [hCut]
  rw [integral_sub hI₀ hI₁,hCurrent]
  ring

end DufetelleMath.MathematicalFinance
