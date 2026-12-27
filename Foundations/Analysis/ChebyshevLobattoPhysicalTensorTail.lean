/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Analysis.ChebyshevLobattoAnalyticTensorTail
import Foundations.Analysis.ChebyshevTensorAffineDerivatives

/-! Published mixed derivative tail in the volatility coordinates. -/

open Filter Metric Set
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.Analysis

/-- The rescaled analytic profile maps the real unit square to the pricing square. -/
noncomputable def volatilitySquareProfile (P : ℂ → ℂ → ℂ) (d : ℝ) (x y : ℂ) : ℂ :=
  P (1+(d : ℂ)*x) (1+(d : ℂ)*y)

/-- The tensor polynomial written in the original volatility coordinates. -/
noncomputable def ellipseLobattoVolatilityInterpolant (P : ℂ → ℂ → ℂ) (p : ℕ) (d a b : ℝ) : ℂ :=
  ellipseLobattoTensorInterpolant (volatilitySquareProfile P d) p (d⁻¹*a-d⁻¹) (d⁻¹*b-d⁻¹)

/-- The mixed derivative error in the original coordinates has precisely
the published scale factor `8 H / d^(i+j)`. -/
theorem norm_ellipseLobattoVolatilityInterpolant_mixed_error_le
    (P : ℂ → ℂ → ℂ) {β d R H : ℝ} (hβ : 1 < β) (hd : 0 < d) (hH : 0 ≤ H)
    (hFit : d*((β+β⁻¹)/2) < R)
    (hLeft : ∀ b ∈ ball (1 : ℂ) R, DifferentiableOn ℂ (fun a => P a b) (ball (1 : ℂ) R))
    (hRight : ∀ a ∈ ball (1 : ℂ) R, DifferentiableOn ℂ (P a) (ball (1 : ℂ) R))
    (hP : ∀ a ∈ ball (1 : ℂ) R, ∀ b ∈ ball (1 : ℂ) R, ‖P a b‖ ≤ H)
    {p : ℕ} (hp : 0 < p) (i j : ℕ)
    {a b : ℝ} (ha : |a-1| < d) (hb : |b-1| < d) :
    ‖iteratedDeriv j (fun z : ℝ => iteratedDeriv i (fun w : ℝ => P w z) a) b -
      iteratedDeriv j (fun z => iteratedDeriv i (fun w => ellipseLobattoVolatilityInterpolant P p d w z) a) b‖ ≤
      (8*H/d^(i+j))*(∑' k : ℕ × ℕ, if p < k.1 ∨ p < k.2 then
        (k.1 : ℝ)^(2*i)*(k.2 : ℝ)^(2*j)*(β⁻¹)^(k.1+k.2) else 0) := by
  let f := volatilitySquareProfile P d
  let J (z : ℂ) := 1+(d : ℂ)*z
  let X (z : ℝ) := d⁻¹*z-d⁻¹
  let c := d⁻¹
  let e := -d⁻¹
  let C := ellipseChebyshevTensorCoefficient f
  let U := chebyshevTensorDerivativeSeries C id id
  let V := chebyshevTensorDerivativeSeries C (chebyshevLobattoFold p) (chebyshevLobattoFold p)
  have hImage : bernsteinEllipsePoint '' (closedBall (0 : ℂ) β \ ball 0 1) ⊆ ball (0 : ℂ) (R/d) :=
    bernsteinEllipsePoint_image_subset_scaled_disk hd hFit
  have hJ (z : ℂ) (hz : z ∈ ball (0 : ℂ) (R/d)) : J z ∈ ball (1 : ℂ) R := by
    have h : ‖z‖ < R/d := by simpa only [mem_ball,dist_zero_right] using hz
    rw [mem_ball,dist_eq_norm,show J z-1 = (d : ℂ)*z by dsimp only [J]; ring,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le]
    exact (by simpa only [mul_comm] using (lt_div_iff₀ hd).mp h)
  have hJD : Differentiable ℂ J := by
    dsimp only [J]
    fun_prop
  have hL (z : ℂ) (hz : z ∈ ball (0 : ℂ) (R/d)) :
      DifferentiableOn ℂ (fun w => f w z) (ball (0 : ℂ) (R/d)) :=
    (hLeft _ (hJ z hz)).comp hJD.differentiableOn hJ
  have hD (z : ℂ) (hz : z ∈ ball (0 : ℂ) (R/d)) :
      DifferentiableOn ℂ (f z) (ball (0 : ℂ) (R/d)) :=
    (hRight _ (hJ z hz)).comp hJD.differentiableOn hJ
  have hB (z : ℂ) (hz : z ∈ ball (0 : ℂ) (R/d)) (w : ℂ) (hw : w ∈ ball (0 : ℂ) (R/d)) :
      ‖f z w‖ ≤ H := hP _ (hJ z hz) _ (hJ w hw)
  have hX (z : ℝ) : X z = (z-1)/d := by dsimp [X]; ring
  have hNorm (z : ℝ) (hz : |z-1| < d) : X z ∈ Ioo (-1 : ℝ) 1 := by
    change -(1 : ℝ) < X z ∧ X z < 1
    rw [← abs_lt,hX,abs_div,abs_of_pos hd]
    exact (div_lt_iff₀ hd).mpr (by simpa only [one_mul] using hz)
  have hxa := hNorm a ha
  have hxb := hNorm b hb
  have hXc : Continuous X := (continuous_const.mul continuous_id).sub continuous_const
  have hOpen (z : ℝ) (hz : X z ∈ Ioo (-1 : ℝ) 1) : ∀ᶠ w in 𝓝 z, X w ∈ Ioo (-1 : ℝ) 1 :=
    hXc.continuousAt (isOpen_Ioo.mem_nhds hz)
  have hJX (z : ℝ) : J (X z : ℂ) = (z : ℂ) := by
    have he : 1+d*X z = z := by rw [hX]; field_simp [hd.ne']; ring
    dsimp only [J]
    exact_mod_cast he
  have hFn : (fun z : ℝ => iteratedDeriv i (fun w : ℝ => P w z) a) =ᶠ[𝓝 b]
      (fun z : ℝ => iteratedDeriv i (fun w : ℝ => U 0 0 (X w) (X z)) a) := by
    filter_upwards [hOpen b hxb] with z hz
    have he : (fun w : ℝ => P w z) =ᶠ[𝓝 a] (fun w : ℝ => U 0 0 (X w) (X z)) := by
      filter_upwards [hOpen a hxa] with w hw
      have hs := chebyshevTensorDerivativeSeries_zero_eq_of_ellipse f hβ hH hImage hL hD hB
        (Ioo_subset_Icc_self hw) (Ioo_subset_Icc_self hz)
      change U 0 0 (X w) (X z) = P (J (X w : ℂ)) (J (X z : ℂ)) at hs
      rw [hJX,hJX] at hs
      exact hs.symm
    exact he.iteratedDeriv_eq i
  have hCoeff := norm_ellipseChebyshevTensorCoefficient_le f hβ.le hH hImage hL hD hB
  have hq₀ : 0 ≤ β⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hβ).le
  have hq₁ : β⁻¹ < 1 := inv_lt_one_of_one_lt₀ hβ
  have hRaw := iteratedDeriv_chebyshevTensorSeries_affine_coordinates C hq₀ hq₁ hCoeff id id
    (fun _ => le_rfl) (fun _ => le_rfl) i j c c e e hxa hxb
  have hFold := iteratedDeriv_chebyshevTensorSeries_affine_coordinates C hq₀ hq₁ hCoeff
    (chebyshevLobattoFold p) (chebyshevLobattoFold p) (fun k => (chebyshevLobattoFold_le p k).2)
    (fun k => (chebyshevLobattoFold_le p k).2) i j c c e e hxa hxb
  have hRaw' : iteratedDeriv j (fun z : ℝ => iteratedDeriv i (fun w : ℝ => P w z) a) b =
      (c^i*c^j) • U i j (X a) (X b) := (hFn.iteratedDeriv_eq j).trans hRaw
  have hFold' : iteratedDeriv j (fun z => iteratedDeriv i (fun w => ellipseLobattoVolatilityInterpolant P p d w z) a) b =
      (c^i*c^j) • V i j (X a) (X b) := hFold
  have hTail : ‖U i j (X a) (X b)-V i j (X a) (X b)‖ ≤ _ :=
    norm_chebyshevLobatto_tensor_derivative_alias_tail_le C hp i j hq₀ hq₁ hCoeff
      (abs_le.mpr ⟨hxa.1.le,hxa.2.le⟩) (abs_le.mpr ⟨hxb.1.le,hxb.2.le⟩)
  have hc : 0 ≤ c^i*c^j := by dsimp only [c]; positivity
  rw [hRaw',hFold',← smul_sub,norm_smul,Real.norm_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left hTail hc).trans_eq ?_
  simp only [c,inv_pow,div_eq_mul_inv]
  ring

end DufetelleMath.Analysis
