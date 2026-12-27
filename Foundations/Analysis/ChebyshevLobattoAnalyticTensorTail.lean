/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ChebyshevLobattoTensorPolynomial
import Foundations.Analysis.ChebyshevScaledEllipseDisk

/-! Quantitative errors of the real Lobatto interpolant of a bounded analytic bidisk profile. -/

open Filter Metric Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.Analysis

/-- The tensor Lobatto interpolant, equivalently the series with both indices folded. -/
noncomputable def ellipseLobattoTensorInterpolant (f : ℂ → ℂ → ℂ) (p : ℕ) (x y : ℝ) : ℂ :=
  chebyshevTensorDerivativeSeries (ellipseChebyshevTensorCoefficient f)
    (chebyshevLobattoFold p) (chebyshevLobattoFold p) 0 0 x y

/-- On the real open square, the actual mixed derivative error is bounded
by the Chebyshev terms excluded from the rectangular degree cutoff. -/
theorem norm_ellipseLobattoTensorInterpolant_mixed_error_le
    (f : ℂ → ℂ → ℂ) {β R H : ℝ} (hβ : 1 < β) (hH : 0 ≤ H)
    (hImage : bernsteinEllipsePoint '' (closedBall (0 : ℂ) β \ ball 0 1) ⊆ ball (0 : ℂ) R)
    (hLeft : ∀ b ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (fun a => f a b) (ball (0 : ℂ) R))
    (hRight : ∀ a ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (f a) (ball (0 : ℂ) R))
    (hBound : ∀ a ∈ ball (0 : ℂ) R, ∀ b ∈ ball (0 : ℂ) R, ‖f a b‖ ≤ H)
    {p : ℕ} (hp : 0 < p) (i j : ℕ)
    {x y : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hy : y ∈ Ioo (-1 : ℝ) 1) :
    ‖iteratedDeriv j (fun z : ℝ => iteratedDeriv i (fun w : ℝ => f w z) x) y -
      iteratedDeriv j (fun z => iteratedDeriv i (fun w => ellipseLobattoTensorInterpolant f p w z) x) y‖ ≤
      8*H*(∑' k : ℕ × ℕ, if p < k.1 ∨ p < k.2 then
        (k.1 : ℝ)^(2*i)*(k.2 : ℝ)^(2*j)*(β⁻¹)^(k.1+k.2) else 0) := by
  let C := ellipseChebyshevTensorCoefficient f
  let S := chebyshevTensorDerivativeSeries C id id
  have hCoeff := norm_ellipseChebyshevTensorCoefficient_le f hβ.le hH hImage hLeft hRight hBound
  have hq₀ : 0 ≤ β⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hβ).le
  have hq₁ : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hFn : (fun z : ℝ => iteratedDeriv i (fun w : ℝ => f w z) x) =ᶠ[𝓝 y]
      (fun z : ℝ => iteratedDeriv i (fun w : ℝ => S 0 0 w z) x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
    have hLeftEq : (fun w : ℝ => f w z) =ᶠ[𝓝 x] (fun w : ℝ => S 0 0 w z) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with w hw
      exact (chebyshevTensorDerivativeSeries_zero_eq_of_ellipse f hβ hH hImage hLeft hRight hBound
        (Ioo_subset_Icc_self hw) (Ioo_subset_Icc_self hz)).symm
    exact hLeftEq.iteratedDeriv_eq i
  have hExact : iteratedDeriv j (fun z : ℝ => iteratedDeriv i (fun w : ℝ => f w z) x) y = S i j x y :=
    (hFn.iteratedDeriv_eq j).trans (iteratedDeriv_chebyshevTensorSeries_coordinates C hq₀ hq₁ hCoeff id id
      (fun _ => le_rfl) (fun _ => le_rfl) i j hx hy)
  have hFold := iteratedDeriv_chebyshevTensorSeries_coordinates C hq₀ hq₁ hCoeff
    (chebyshevLobattoFold p) (chebyshevLobattoFold p) (fun k => (chebyshevLobattoFold_le p k).2)
    (fun k => (chebyshevLobattoFold_le p k).2) i j hx hy
  have h := norm_chebyshevLobatto_tensor_derivative_alias_tail_le C hp i j hq₀ hq₁ hCoeff
    (abs_le.mpr ⟨hx.1.le,hx.2.le⟩) (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
  rw [hExact]
  change ‖S i j x y-iteratedDeriv j (fun z => iteratedDeriv i (fun w =>
    chebyshevTensorDerivativeSeries C (chebyshevLobattoFold p) (chebyshevLobattoFold p) 0 0 w z) x) y‖ ≤ _
  exact hFold.symm ▸ h

/-- The interpolant reproduces the original bidisk profile at every tensor Lobatto node. -/
theorem ellipseLobattoTensorInterpolant_at_nodes
    (f : ℂ → ℂ → ℂ) {β R H : ℝ} (hβ : 1 < β) (hH : 0 ≤ H)
    (hImage : bernsteinEllipsePoint '' (closedBall (0 : ℂ) β \ ball 0 1) ⊆ ball (0 : ℂ) R)
    (hLeft : ∀ b ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (fun a => f a b) (ball (0 : ℂ) R))
    (hRight : ∀ a ∈ ball (0 : ℂ) R, DifferentiableOn ℂ (f a) (ball (0 : ℂ) R))
    (hBound : ∀ a ∈ ball (0 : ℂ) R, ∀ b ∈ ball (0 : ℂ) R, ‖f a b‖ ≤ H)
    {p : ℕ} (hp : 0 < p) (j l : ℕ) :
    let x := Real.cos (j*Real.pi/p)
    let y := Real.cos (l*Real.pi/p)
    ellipseLobattoTensorInterpolant f p x y = f x y := by
  intro x y
  have h := chebyshevLobattoTensorSeries_at_nodes (ellipseChebyshevTensorCoefficient f) hp j l
  exact h.symm.trans (chebyshevTensorDerivativeSeries_zero_eq_of_ellipse f hβ hH hImage hLeft hRight hBound
    ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩ ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)

end DufetelleMath.Analysis
