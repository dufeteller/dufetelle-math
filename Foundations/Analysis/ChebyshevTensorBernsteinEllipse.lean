/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ChebyshevTensorCoefficientHolomorphy
import Foundations.Analysis.ChebyshevLobattoTensorDerivatives

/-! Chebyshev coefficients and reconstruction on a product of Bernstein ellipses. -/

open Complex MeasureTheory Metric Polynomial Polynomial.Chebyshev Set

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.Analysis

/-- The tensor coefficient obtained by taking the two univariate coefficients in sequence. -/
noncomputable def ellipseChebyshevTensorCoefficient (f : ℂ → ℂ → ℂ) (k : ℕ × ℕ) : ℂ :=
  ellipseChebyshevCoefficient (fun y => ellipseChebyshevCoefficient (fun x => f x y) k.1) k.2

/-- Separate holomorphy with a common bound on a disk containing the ellipse
implies the geometric bound `4 H β^(-k-l)` for the tensor coefficients. -/
theorem norm_ellipseChebyshevTensorCoefficient_le
    (f : ℂ → ℂ → ℂ) {β R H : ℝ} (hβ : 1 ≤ β) (hH : 0 ≤ H)
    (hImage : bernsteinEllipsePoint '' (closedBall (0 : ℂ) β \ ball 0 1) ⊆ ball (0 : ℂ) R)
    (hLeft : ∀ b ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (fun a => f a b) (ball (0 : ℂ) R))
    (hRight : ∀ a ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (f a) (ball (0 : ℂ) R))
    (hBound : ∀ a ∈ ball (0 : ℂ) R, ∀ b ∈ ball (0 : ℂ) R, ‖f a b‖ ≤ H)
    (k : ℕ × ℕ) : ‖ellipseChebyshevTensorCoefficient f k‖ ≤ 4*H*(β⁻¹)^(k.1+k.2) := by
  let g (y : ℂ) := ellipseChebyshevCoefficient (fun x => f x y) k.1
  have hUnit (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : bernsteinEllipsePoint w ∈ ball (0 : ℂ) R := by
    have hd := mem_sphere.mp hw
    exact hImage ⟨w,⟨mem_closedBall.mpr (hd.trans_le hβ),fun hw' => (mem_ball.mp hw').ne hd⟩,rfl⟩
  have hOuter (w : ℂ) (hw : w ∈ sphere (0 : ℂ) β) : bernsteinEllipsePoint w ∈ ball (0 : ℂ) R := by
    have hd := mem_sphere.mp hw
    exact hImage ⟨w,⟨mem_closedBall.mpr hd.le,fun hw' => not_lt_of_ge (hd.trans_ge hβ) (mem_ball.mp hw')⟩,rfl⟩
  have hg : DifferentiableOn ℂ g (ball (0 : ℂ) R) :=
    (analyticOnNhd_ellipseChebyshevCoefficient_right f k.1 hUnit
      (fun b hb => (hLeft b hb).continuousOn) hRight hBound).differentiableOn
  have hgB (b : ℂ) (hb : b ∈ ball (0 : ℂ) R) : ‖g b‖ ≤ 2*H*(β⁻¹)^k.1 :=
    norm_ellipseChebyshevCoefficient_le (fun a => f a b) hβ hH k.1 isOpen_ball (hLeft b hb) hImage
      (fun w hw => hBound _ (hOuter w hw) _ hb)
  have hG₀ : 0 ≤ 2*H*(β⁻¹)^k.1 := by
    have hβ₀ := zero_lt_one.trans_le hβ
    positivity
  calc
    _ = ‖ellipseChebyshevCoefficient g k.2‖ := rfl
    _ ≤ 2*(2*H*(β⁻¹)^k.1)*(β⁻¹)^k.2 :=
      norm_ellipseChebyshevCoefficient_le g hβ hG₀ k.2 isOpen_ball hg hImage (fun w hw => hgB _ (hOuter w hw))
    _ = _ := by rw [pow_add]; ring

end DufetelleMath.Analysis
