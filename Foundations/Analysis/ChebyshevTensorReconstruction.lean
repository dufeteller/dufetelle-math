/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ChebyshevTensorBernsteinEllipse

/-! Reconstruction of a separately analytic profile from its tensor Chebyshev coefficients. -/

open Complex Metric Set Polynomial Polynomial.Chebyshev

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- The absolutely convergent tensor Chebyshev series reconstructs the
real values, including the boundary of the interpolation square. -/
theorem chebyshevTensorDerivativeSeries_zero_eq_of_ellipse
    (f : ℂ → ℂ → ℂ) {β R H : ℝ} (hβ : 1 < β) (hH : 0 ≤ H)
    (hImage : bernsteinEllipsePoint '' (closedBall (0 : ℂ) β \ ball 0 1) ⊆ ball (0 : ℂ) R)
    (hLeft : ∀ b ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (fun a => f a b) (ball (0 : ℂ) R))
    (hRight : ∀ a ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (f a) (ball (0 : ℂ) R))
    (hBound : ∀ a ∈ ball (0 : ℂ) R, ∀ b ∈ ball (0 : ℂ) R, ‖f a b‖ ≤ H)
    {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    chebyshevTensorDerivativeSeries (ellipseChebyshevTensorCoefficient f) id id 0 0 x y = f x y := by
  let C := ellipseChebyshevTensorCoefficient f
  let g (i : ℕ) (y : ℂ) := ellipseChebyshevCoefficient (fun x => f x y) i
  let q := β⁻¹
  have hq₀ : 0 ≤ q := inv_nonneg.mpr (zero_lt_one.trans hβ).le
  have hq₁ : q < 1 := inv_lt_one_of_one_lt₀ hβ
  have hS (r : ℝ) (hr₁ : 1 ≤ r) (hr₂ : r ≤ β) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) r) :
      bernsteinEllipsePoint w ∈ ball (0 : ℂ) R := by
    have hh := mem_sphere.mp hw
    exact hImage ⟨w,⟨mem_closedBall.mpr (hh.trans_le hr₂),fun hw' => not_lt_of_ge (hr₁.trans hh.ge) (mem_ball.mp hw')⟩,rfl⟩
  have hUnit := hS 1 le_rfl hβ.le
  have hOuter := hS β hβ.le le_rfl
  have hR : 1 < R := by
    have h := hUnit 1 (by simp [mem_sphere,dist_zero_right])
    simpa [bernsteinEllipsePoint,mem_ball,dist_zero_right] using h
  have hyR : (y : ℂ) ∈ ball 0 R := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr hy).trans_lt hR
  have hDiff (i : ℕ) : DifferentiableOn ℂ (g i) (ball 0 R) :=
    (analyticOnNhd_ellipseChebyshevCoefficient_right f i hUnit
      (fun z hz => (hLeft z hz).continuousOn) hRight hBound).differentiableOn
  have hg (i : ℕ) (b : ℂ) (hb : b ∈ ball (0 : ℂ) R) : ‖g i b‖ ≤ 2*H*q^i :=
    norm_ellipseChebyshevCoefficient_le (fun a => f a b) hβ.le hH i isOpen_ball (hLeft b hb) hImage
      (fun w hw => hBound _ (hOuter w hw) _ hb)
  have hX : (∑' i : ℕ, (T ℝ (i : ℤ)).eval x • g i y) = f x y :=
    (hasSum_ellipseChebyshevSeries (fun a => f a y) hβ hH isOpen_ball (hLeft y hyR) hImage
      (fun w hw => hBound _ (hOuter w hw) _ hyR) hx).tsum_eq
  have hY (i : ℕ) : HasSum (fun j : ℕ => (T ℝ (j : ℤ)).eval y • C (i,j)) (g i y) :=
    hasSum_ellipseChebyshevSeries (g i) hβ (show 0 ≤ 2*H*q^i by positivity) isOpen_ball
      (hDiff i) hImage (fun w hw => hg i _ (hOuter w hw)) hy
  let term (k : ℕ × ℕ) := ((T ℝ (k.1 : ℤ)).eval x*(T ℝ (k.2 : ℤ)).eval y) • C k
  have hcoeff := norm_ellipseChebyshevTensorCoefficient_le f hβ.le hH hImage hLeft hRight hBound
  have hgq : Summable (fun k : ℕ => q^k) := summable_geometric_of_lt_one hq₀ hq₁
  have hMaj := (hgq.mul_of_nonneg hgq (fun _ => pow_nonneg hq₀ _) (fun _ => pow_nonneg hq₀ _)).mul_left (4*H)
  have hTerm : Summable term := by
    refine Summable.of_norm_bounded hMaj (fun k => ?_)
    simpa only [term,chebyshevDerivativeMode,chebyshevDerivativeMajorant,Nat.mul_zero,pow_zero,one_mul,
      Function.iterate_zero, id_eq] using norm_chebyshevDerivativeTensorTerm_le C hcoeff 0 0 k le_rfl le_rfl
        (abs_le.mpr hx) (abs_le.mpr hy)
  have hFiber (i : ℕ) : HasSum (fun j => term (i,j)) ((T ℝ (i : ℤ)).eval x • g i y) := by
    simpa only [term,smul_smul] using (hY i).const_smul ((T ℝ (i : ℤ)).eval x)
  change (∑' k, term k) = f x y
  rw [hTerm.tsum_prod' (fun i => (hFiber i).summable)]
  simp_rw [(hFiber _).tsum_eq]
  exact hX

end DufetelleMath.Analysis
