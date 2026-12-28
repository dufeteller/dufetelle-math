/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! Deterministic coefficient calculations for the transformed
spot-dependent smile calibration. -/

open Real MeasureTheory

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- The orthogonal Brownian drift tilt in the transformed coordinates. -/
noncomputable def smileLocalTilt (b V c Ft Fz Fzz : ℝ) : ℝ :=
  (-Ft/Fz-b*V*(Fz+Fzz/Fz-1)/2)/Real.sqrt (c*b*V)

/-- The time derivative, transformed drift and quadratic variation
reproduce the physical leverage drift exactly. -/
theorem smileLocalTilt_transformed_drift
    {b V c Ft Fz Fzz : ℝ} (hb : 0 < b) (hV : 0 < V) (hc : 0 < c) (hF : Fz ≠ 0) :
    Ft+Fz*(-b*V/2+Real.sqrt (c*b*V)*smileLocalTilt b V c Ft Fz Fzz)+Fzz*b*V/2 =
      -b*V*Fz^2/2 := by
  have hS : 0 < Real.sqrt (c*b*V) := Real.sqrt_pos.mpr (by positivity)
  unfold smileLocalTilt
  field_simp [hS.ne',hF]
  ring

/-- The first derivative of an affine numerator divided by an affine
positive Jacobian, in unnormalized coordinates. -/
noncomputable def smileAffineQuotientSlope (N F n d : ℝ) : ℝ :=
  n/F-N*d/F^2

/-- The second derivative of the same affine quotient. -/
noncomputable def smileAffineQuotientCurvature (N F n d : ℝ) : ℝ :=
  -(2*n*d/F^2)+2*N*d^2/F^3

/-- Both derivatives of a quotient of affine functions have the
explicit formulas used to control the transformed diffusion. -/
theorem smileAffineQuotient_variations {N F n d t : ℝ} (hF : 0 < F+d*t) :
    HasDerivAt (fun u => (N+n*u)/(F+d*u)) (smileAffineQuotientSlope (N+n*t) (F+d*t) n d) t ∧
    HasDerivAt (fun u => smileAffineQuotientSlope (N+n*u) (F+d*u) n d)
      (smileAffineQuotientCurvature (N+n*t) (F+d*t) n d) t := by
  have hN : HasDerivAt (fun u => N+n*u) n t := by
    simpa only [id_eq,mul_one] using HasDerivAt.const_add N ((hasDerivAt_id t).const_mul n)
  have hD : HasDerivAt (fun u => F+d*u) d t := by
    simpa only [id_eq,mul_one] using HasDerivAt.const_add F ((hasDerivAt_id t).const_mul d)
  have hRatio := hN.div hD hF.ne'
  have hD₁ := (hasDerivAt_const t n).div hD hF.ne'
  have hD₂ := (hN.mul_const d).div (hD.pow 2) (pow_ne_zero _ hF.ne')
  refine ⟨?_,?_⟩
  · convert hRatio using 1
    unfold smileAffineQuotientSlope
    field_simp [hF.ne']
  · have hh := HasDerivAt.sub hD₁ hD₂
    change HasDerivAt (fun u => smileAffineQuotientSlope (N+n*u) (F+d*u) n d) _ t at hh
    convert hh using 1
    dsimp only [smileAffineQuotientCurvature,Pi.pow_apply]
    norm_num
    field_simp [hF.ne']
    ; ring

/-- Bounds for the two quotient derivatives on the chart where the
spatial Jacobian is at least one half. -/
theorem smileAffineQuotient_variations_bound {N F n d : ℝ} (hF : 1/2 ≤ F) :
    |smileAffineQuotientSlope N F n d| ≤ 2*|n|+4*|N| *|d| ∧
    |smileAffineQuotientCurvature N F n d| ≤ 8*|n| *|d|+16*|N| *|d|^2 := by
  have hF₀ := (by norm_num : (0:ℝ) < 1/2).trans_le hF
  have hF₂ : (1/2:ℝ)^2 ≤ F^2 := pow_le_pow_left₀ (by norm_num) hF 2
  have hF₃ : (1/2:ℝ)^3 ≤ F^3 := pow_le_pow_left₀ (by norm_num) hF 3
  have h1 (z : ℝ) (hz : 0 ≤ z) : z/F ≤ 2*z := by
    apply (div_le_iff₀ hF₀).2
    nlinarith only [mul_le_mul_of_nonneg_left hF hz]
  have h2 (z : ℝ) (hz : 0 ≤ z) : z/F^2 ≤ 4*z := by
    apply (div_le_iff₀ (sq_pos_of_pos hF₀)).2
    nlinarith only [mul_le_mul_of_nonneg_left hF₂ hz]
  have h3 (z : ℝ) (hz : 0 ≤ z) : z/F^3 ≤ 8*z := by
    apply (div_le_iff₀ (pow_pos hF₀ 3)).2
    nlinarith only [mul_le_mul_of_nonneg_left hF₃ hz]
  constructor
  · unfold smileAffineQuotientSlope
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_div,abs_of_nonneg hF₀.le,abs_of_nonneg (sq_nonneg F),abs_mul]
    exact (add_le_add (h1 _ (abs_nonneg _)) (h2 _ (mul_nonneg (abs_nonneg _) (abs_nonneg _)))).trans_eq (by ring)
  · unfold smileAffineQuotientCurvature
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_div,abs_div,abs_of_nonneg (sq_nonneg F),abs_of_nonneg (pow_nonneg hF₀.le 3),
      abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
      abs_of_nonneg (sq_nonneg d), ← sq_abs d]
    exact (add_le_add (h2 _ (by positivity)) (h3 _ (by positivity))).trans_eq (by ring)

/-- A local-tilt derivative has one inverse-volatility term and one
volatility term. -/
noncomputable def smileLocalTiltVariation (b V c A B : ℝ) : ℝ :=
  (-A-b*V*B/2)/Real.sqrt (c*b*V)

/-- Actual directional derivatives along an affine parameter line
of the time derivative, spatial Jacobian and spatial curvature. -/
theorem smileLocalTilt_variations
    {b V c Ft Fz Fzz f g h t : ℝ} (hZ : 0 < Fz+g*t) :
    let D1 := fun u =>
      smileLocalTiltVariation b V c
        (smileAffineQuotientSlope (Ft+f*u) (Fz+g*u) f g)
        (g+smileAffineQuotientSlope (Fzz+h*u) (Fz+g*u) h g)
    let D2 :=
      smileLocalTiltVariation b V c
        (smileAffineQuotientCurvature (Ft+f*t) (Fz+g*t) f g)
        (smileAffineQuotientCurvature (Fzz+h*t) (Fz+g*t) h g)
    HasDerivAt (fun u => smileLocalTilt b V c (Ft+f*u) (Fz+g*u) (Fzz+h*u)) (D1 t) t ∧
      HasDerivAt D1 D2 t := by
  dsimp only
  obtain ⟨hT,hT'⟩ := smileAffineQuotient_variations (N := Ft) (n := f) hZ
  obtain ⟨hZZ,hZZ'⟩ := smileAffineQuotient_variations (N := Fzz) (n := h) hZ
  have hLinear : HasDerivAt (fun u => Fz+g*u) g t := by
    simpa only [id_eq,mul_one] using HasDerivAt.const_add Fz ((hasDerivAt_id t).const_mul g)
  have hFirst := ((hT.neg).sub ((((hLinear.add hZZ).sub_const 1).const_mul (b*V)).div_const 2)).div_const
    (Real.sqrt (c*b*V))
  have hSecond := ((hT'.neg).sub (((hZZ'.const_add g).const_mul (b*V)).div_const 2)).div_const
    (Real.sqrt (c*b*V))
  constructor
  · change HasDerivAt (fun u => (-(Ft+f*u)/(Fz+g*u)-b*V*(Fz+g*u+(Fzz+h*u)/(Fz+g*u)-1)/2)/
        Real.sqrt (c*b*V)) _ t
    simp only [neg_div]
    exact hFirst
  · exact hSecond

/-- The inverse-volatility and volatility terms admit separate
bounds. Their sum is bounded by a constant times
√V + 1/√V, whose square gives V + 2 + 1/V. -/
theorem smileLocalTiltVariation_abs_le {b V c A B U W : ℝ}
    (hb : 0 < b) (hV : 0 < V) (hc : 0 < c) (hA : |A| ≤ U) (hB : |B| ≤ W) :
    |smileLocalTiltVariation b V c A B| ≤
      (U+b*W/2)/Real.sqrt (c*b)*(Real.sqrt V+(Real.sqrt V)⁻¹) := by
  have hs : 0 < Real.sqrt (c*b) := Real.sqrt_pos.mpr (by positivity)
  have hv : 0 < Real.sqrt V := Real.sqrt_pos.mpr hV
  have hS : Real.sqrt V^2 = V := Real.sq_sqrt hV.le
  have hU := (abs_nonneg A).trans hA
  have hW := (abs_nonneg B).trans hB
  rw [smileLocalTiltVariation,Real.sqrt_mul (show 0 ≤ c*b by positivity),
    abs_div,abs_of_pos (mul_pos hs hv)]
  have hNumer : |-A-b*V*B/2| ≤ U+b*V*W/2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg,abs_div,abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),abs_mul,
      abs_of_nonneg (mul_nonneg hb.le hV.le)]
    gcongr
  refine (div_le_div_of_nonneg_right hNumer (mul_nonneg hs.le hv.le)).trans ?_
  have he : (U+b*V*W/2)/(Real.sqrt (c*b)*Real.sqrt V) =
      (U*(Real.sqrt V)⁻¹+(b*W/2)*Real.sqrt V)/Real.sqrt (c*b) := by
    field_simp [hs.ne',hv.ne']
    nlinarith only [congrArg (fun x => b*W*x) hS]
  rw [he]
  conv_rhs => rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hs.le
  have hw := mul_nonneg (show 0 ≤ b*W/2 by positivity) (inv_nonneg.mpr hv.le)
  have hu := mul_nonneg hU hv.le
  nlinarith only [hw,hu]

/-- Squaring the control function yields the exact integrability
budget for conditioning on a factor path. -/
theorem smileLocalTilt_energy_weight {V : ℝ} (hV : 0 < V) :
    (Real.sqrt V+(Real.sqrt V)⁻¹)^2 = V+2+V⁻¹ := by
  have hS := (Real.sqrt_pos.mpr hV).ne'
  conv_rhs => rw [← Real.sq_sqrt hV.le]
  field_simp [hS]
  ring

/-- The factor and its inverse control the conditional quadratic
energy of every tilt derivative that has the pointwise bound. -/
theorem smileLocalTilt_energy_of_factor_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {V h : Ω → ℝ}
    (hV₀ : ∀ᵐ ω ∂μ, 0 < V ω)
    (hV : Integrable V μ) (hVinv : Integrable (fun ω => (V ω)⁻¹) μ)
    (hh : AEStronglyMeasurable h μ) {K : ℝ}
    (hBound : ∀ᵐ ω ∂μ, |h ω| ≤ K*(Real.sqrt (V ω)+(Real.sqrt (V ω))⁻¹)) :
    Integrable (fun ω => (h ω)^2) μ ∧
      (∫ ω, (h ω)^2 ∂μ) ≤ K^2*(∫ ω, V ω+2+(V ω)⁻¹ ∂μ) := by
  have hI : Integrable (fun ω => V ω+2+(V ω)⁻¹) μ := (hV.add (integrable_const 2)).add hVinv
  have hLe : ∀ᵐ ω ∂μ, (h ω)^2 ≤ K^2*(V ω+2+(V ω)⁻¹) := by
    filter_upwards [hV₀,hBound] with ω hw hb
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rwa [sq_abs,mul_pow,smileLocalTilt_energy_weight hw] at h₂
  have hI' : Integrable (fun ω => (h ω)^2) μ :=
    (hI.const_mul (K^2)).mono' (hh.pow 2) (by
      filter_upwards [hLe] with ω hb
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact ⟨hI', (integral_mono_ae hI' (hI.const_mul (K^2)) hLe).trans_eq (integral_const_mul _ _)⟩

end DufetelleMath.MathematicalFinance
