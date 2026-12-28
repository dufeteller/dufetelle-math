/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.DominatedHolomorphicIntegral
import Foundations.Analysis.ChebyshevBernsteinEllipse

/-! A Chebyshev coefficient of a bounded analytic slice remains analytic in the other parameter. -/

open Complex Filter MeasureTheory Metric Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- The first Chebyshev coefficient family is holomorphic in the second
parameter under separate holomorphy and a common bound on the unit contour. -/
theorem analyticOnNhd_ellipseChebyshevCoefficient_right
    (f : ℂ → ℂ → ℂ) (k : ℕ) {c : ℂ} {R H : ℝ}
    (hUnit : ∀ w ∈ sphere (0 : ℂ) 1, bernsteinEllipsePoint w ∈ ball (0 : ℂ) R)
    (hLeft : ∀ b ∈ ball c R, ContinuousOn (fun a => f a b) (ball (0 : ℂ) R))
    (hRight : ∀ a ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (f a) (ball c R))
    (hBound : ∀ a ∈ ball (0 : ℂ) R, ∀ b ∈ ball c R, ‖f a b‖ ≤ H) :
    AnalyticOnNhd ℂ (fun b => ellipseChebyshevCoefficient (fun a => f a b) k) (ball c R) := by
  classical
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  let C (θ : ℝ) := circleMap 0 1 θ
  let D (θ : ℝ) := bernsteinEllipsePoint (C θ)
  let F (b : ℂ) (θ : ℝ) := if b ∈ ball c R then ((C θ)⁻¹)^k*f (D θ) b else 0
  have hC (θ : ℝ) : ‖C θ‖ = 1 := by
    have h := Set.mem_range_self (f := circleMap 0 1) θ
    rw [range_circleMap] at h
    simpa only [C,mem_sphere,dist_zero_right,abs_one] using h
  have hCne (θ : ℝ) : C θ ≠ 0 := by
    intro h
    have hn := (congrArg norm h).symm.trans (hC θ)
    norm_num at hn
  have hD (θ : ℝ) : D θ ∈ ball (0 : ℂ) R := hUnit _ (by simpa only [mem_sphere,dist_zero_right] using hC θ)
  have hCC : Continuous C := (continuous_circleMap 0 1)
  have hDC : Continuous D := by
    dsimp only [D,bernsteinEllipsePoint]
    exact (hCC.add (hCC.inv₀ hCne)).div_const _
  have hMeas (b : ℂ) : AEStronglyMeasurable (F b) ν := by
    by_cases hb : b ∈ ball c R
    · have hfb := (hLeft b hb).comp_continuous hDC hD
      have hAll : Continuous (fun θ => ((C θ)⁻¹)^k*f (D θ) b) := ((hCC.inv₀ hCne).pow k).mul hfb
      simpa only [F,ite_eq_left hb] using hAll.measurable.aestronglyMeasurable (μ := ν)
    · simpa only [F,ite_eq_right hb] using
        (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0 : ℂ)) ν)
  have hDiff : ∀ᵐ θ ∂ν, DifferentiableOn ℂ (F · θ) (ball c R) := by
    apply ae_of_all
    intro θ
    exact ((hRight _ (hD θ)).const_mul _).congr (fun b hb => ite_eq_left hb)
  have hDom : ∀ᵐ θ ∂ν, ∀ b ∈ ball c R, ‖F b θ‖ ≤ (fun _ : ℝ => H) θ := by
    apply ae_of_all
    intro θ b hb
    simpa only [F,ite_eq_left hb,norm_mul,norm_pow,norm_inv,hC,inv_one,one_pow,one_mul] using hBound _ (hD θ) b hb
  have hHol := analyticOnNhd_integral_of_dominated_ball hMeas hDiff (integrable_const H : Integrable _ ν) hDom
  let A : ℂ := (if k = 0 then 1 else 2)*(2*Real.pi*I)⁻¹*I
  have hEq (b : ℂ) (hb : b ∈ ball c R) :
      ellipseChebyshevCoefficient (fun a => f a b) k = A*(∫ θ, F b θ ∂ν) := by
    have hLaurent : ellipseLaurentCoefficient ((fun a => f a b) ∘ bernsteinEllipsePoint) 1 k =
        (2*Real.pi*I : ℂ)⁻¹*(I*(∫ θ, F b θ ∂ν)) := by
      unfold ellipseLaurentCoefficient circleIntegral
      rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*Real.pi),← integral_const_mul]
      apply congrArg ((2*Real.pi*I : ℂ)⁻¹ * ·)
      apply integral_congr_ae
      apply ae_of_all
      intro θ
      simp only [deriv_circleMap,smul_eq_mul,Function.comp_apply,F,ite_eq_left hb,C,D]
      have hn : circleMap (0 : ℂ) 1 θ ≠ 0 := hCne θ
      field_simp
    by_cases hk : k = 0
    · subst k
      simp only [ellipseChebyshevCoefficient,ite_true,A,hLaurent,one_mul]
      ring
    · simp only [ellipseChebyshevCoefficient,ite_eq_right hk,A,hLaurent,smul_eq_mul]
      ring
  exact AnalyticOnNhd.congr isOpen_ball (analyticOnNhd_const.mul hHol) (fun b hb => (hEq b hb).symm)

end DufetelleMath.Analysis
