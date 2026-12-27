/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! Spatial and temporal scaling in the Heston concentration argument. -/

open MeasureTheory Set Filter Asymptotics
open scoped ContDiff Topology

namespace DufetelleMath.MathematicalFinance

/-- Full-line change of variables for a translated and dilated profile. -/
theorem integral_translated_dilated_profile (f : ℝ → ℝ) (x₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ x, f ((x-x₀)/ℓ)) = ℓ*(∫ x, f x) := by
  calc
    (∫ x, f ((x-x₀)/ℓ)) = ∫ x, f ((x+x₀-x₀)/ℓ) :=
      (integral_add_right_eq_self (fun x => f ((x-x₀)/ℓ)) x₀).symm
    _ = _ := by simp only [add_sub_cancel_right,Measure.integral_comp_div,abs_of_pos hℓ,smul_eq_mul]

/-- The factor `1/ℓ` produced by a price derivative of the rescaled profile. -/
theorem hasDerivAt_translated_dilated_profile {f : ℝ → ℝ} {ℓ x x₀ f' : ℝ}
    (hF : HasDerivAt f f' ((x-x₀)/ℓ)) :
    HasDerivAt (fun z => f ((z-x₀)/ℓ)) (f'/ℓ) x := by
  have hAffine : HasDerivAt (fun z : ℝ => (z-x₀)/ℓ) (1/ℓ) x := ((hasDerivAt_id x).sub_const x₀).div_const ℓ
  have h := HasDerivAt.scomp_of_eq x hF hAffine rfl
  simpa only [Function.comp_def,smul_eq_mul,one_div,one_mul,mul_comm ℓ⁻¹ f',div_eq_mul_inv] using h

/-- A separated price and time profile at parabolic scales has exactly the
square-integral factor `ℓ³`. In particular its energy tends to zero as the
strip concentrates. -/
theorem integral_sq_parabolicSeparation_eq (χ ϕ : ℝ → ℝ) (t₀ x₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ t, ∫ x, (χ ((t-t₀)/ℓ^2)*ϕ ((x-x₀)/ℓ))^2) =
      ℓ^3*(∫ t, (χ t)^2)*(∫ x, (ϕ x)^2) := by
  simp_rw [mul_pow,integral_const_mul,integral_translated_dilated_profile (fun x => (ϕ x)^2) x₀ hℓ]
  rw [integral_mul_const,integral_translated_dilated_profile (fun t => (χ t)^2) t₀ (sq_pos_of_pos hℓ)]
  ring

/-- A price derivative costs `1/ℓ`, leaving one power of `ℓ` in the
space-time energy of the parabolically concentrated score. -/
theorem integral_sq_parabolicSeparation_priceRate_eq
    (χ ϕ : ℝ → ℝ) (t₀ x₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ t, ∫ x, (χ ((t-t₀)/ℓ^2)*ϕ ((x-x₀)/ℓ)/ℓ)^2) =
      ℓ*(∫ t, (χ t)^2)*(∫ x, (ϕ x)^2) := by
  simp_rw [div_pow,integral_div]
  rw [integral_sq_parabolicSeparation_eq χ ϕ t₀ x₀ hℓ]
  field_simp

/-- When the price profile has a primitive, the large time derivative is
a spatial divergence with only one factor of `1/ℓ` in the flux. This is
the scaling used in the dual energy norm. -/
theorem hasDerivAt_parabolicSeparation_timePrimitive
    (χ' Ψ ϕ : ℝ → ℝ) (t₀ x₀ t x : ℝ) {ℓ : ℝ}
    (hΨ : HasDerivAt Ψ (ϕ ((x-x₀)/ℓ)) ((x-x₀)/ℓ)) :
    HasDerivAt (fun z => χ' ((t-t₀)/ℓ^2)*Ψ ((z-x₀)/ℓ)/ℓ)
      (χ' ((t-t₀)/ℓ^2)*ϕ ((x-x₀)/ℓ)/ℓ^2) x := by
  have h := ((hasDerivAt_translated_dilated_profile hΨ).const_mul (χ' ((t-t₀)/ℓ^2))).div_const ℓ
  convert h using 1
  field_simp

/-- At fixed coefficients, the concentrated diagonal source tested against
its own rescaled profile has an exact inverse-width contribution. The
coefficient is the negative Dirichlet energy of that profile. -/
theorem integral_cirConcentratingDiagonalPairing_eq {L : ℝ → ℝ} (hL : ContDiff ℝ 2 L)
    (hSupport : HasCompactSupport L) (x₀ : ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ x, L ((x-x₀)/ℓ)*deriv (deriv L) ((x-x₀)/ℓ)/ℓ^2) =
      -(∫ x, (deriv L x)^2)/ℓ := by
  have hL₁ : ContDiff ℝ 1 L := hL.of_le (by norm_num)
  have hL₂ : ContDiff ℝ (1+1) L := by simpa only [one_add_one_eq_two] using hL
  have hDiff : ContDiff ℝ 1 (deriv L) := hL₂.deriv'
  have hFirst := hL₁.continuous_deriv_one
  have hSecond := hDiff.continuous_deriv_one
  have hF : Integrable (fun x => L x*deriv (deriv L) x) :=
    (hL.continuous.mul hSecond).integrable_of_hasCompactSupport hSupport.mul_right
  have hE : Integrable (fun x => deriv L x*deriv L x) :=
    (hFirst.mul hFirst).integrable_of_hasCompactSupport hSupport.deriv.mul_right
  have hMix : Integrable (fun x => L x*deriv L x) :=
    (hL.continuous.mul hFirst).integrable_of_hasCompactSupport hSupport.mul_right
  have hb := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hL₁.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hDiff.differentiable (by norm_num) x).hasDerivAt) hF hE hMix
  have he : (∫ x, L x*deriv (deriv L) x) = -(∫ x, (deriv L x)^2) := by simpa only [pow_two] using hb
  rw [integral_div,integral_translated_dilated_profile (fun x => L x*deriv (deriv L) x) x₀ hℓ,he]
  field_simp

/-- A test of size at most `B / √ℓ` with a pairing of magnitude at least
`A / ℓ` forces a dual norm at least `A / (B √ℓ)`. -/
theorem cirConcentration_dualNorm_ge_of_test {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ℓ A B : ℝ} (hℓ : 0 < ℓ) (hB : 0 < B) (F : V →L[ℝ] ℝ) (u : V)
    (hTest : ‖u‖ ≤ B/Real.sqrt ℓ) (hPair : A/ℓ ≤ |F u|) : A/(B*Real.sqrt ℓ) ≤ ‖F‖ := by
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
  have hop : |F u| ≤ ‖F‖*‖u‖ := by simpa only [Real.norm_eq_abs] using F.le_opNorm u
  have h := hPair.trans (hop.trans (mul_le_mul_of_nonneg_left hTest (norm_nonneg F)))
  apply (div_le_iff₀ (mul_pos hB hs)).mpr
  calc
    A ≤ ‖F‖*(B/Real.sqrt ℓ)*ℓ := (div_le_iff₀ hℓ).mp h
    _ = ‖F‖*(B*Real.sqrt ℓ) := by
      rw [← Real.sq_sqrt hℓ.le,Real.sqrt_sq hs.le]
      field_simp

/-- A uniform dual-norm lower bound of order `1 / √ℓ` on a plateau of
length `ℓ²` leaves square-integrated dual energy of order `ℓ`. -/
theorem cirConcentration_plateau_dualEnergy_ge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : ℝ → V →L[ℝ] ℝ) (t₀ : ℝ) {ℓ C : ℝ} (hℓ : 0 < ℓ) (hC : 0 ≤ C)
    (hI : IntervalIntegrable (fun t => ‖F t‖^2) volume t₀ (t₀+ℓ^2))
    (hBound : ∀ t ∈ Icc t₀ (t₀+ℓ^2), C/Real.sqrt ℓ ≤ ‖F t‖) :
    C^2*ℓ ≤ ∫ t in t₀..t₀+ℓ^2, ‖F t‖^2 := by
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
  have ht : t₀ ≤ t₀+ℓ^2 := le_add_of_nonneg_right (sq_nonneg ℓ)
  have h := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (c := (C/Real.sqrt ℓ)^2)) hI
    (fun t ht => pow_le_pow_left₀ (div_nonneg hC hs.le) (hBound t ht) 2)
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left,div_pow,Real.sq_sqrt hℓ.le] at h
  refine le_trans ?_ h
  apply le_of_eq
  field_simp

/-- If the candidate linearization leaves a remainder bounded below on the
same scale as the concentrating perturbation norm, it cannot be the
Fréchet derivative. -/
theorem not_hasFDerivAt_of_cirConcentration {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {a : E} (D : E →L[ℝ] F) (u : ℝ → E) {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (hU : Tendsto u (𝓝[>] 0) (𝓝 0))
    (hBound : ∀ᶠ ℓ in 𝓝[>] 0, ‖u ℓ‖ ≤ B*Real.sqrt ℓ)
    (hLower : ∀ᶠ ℓ in 𝓝[>] 0, C*Real.sqrt ℓ ≤ ‖f (a+u ℓ)-f a-D (u ℓ)‖) :
    ¬ HasFDerivAt f D a := by
  intro h
  have hSmall := (hasFDerivAt_iff_isLittleO_nhds_zero.mp h).bound (show 0 < C/(2*B) by positivity)
  have hPos : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, 0 < ℓ := self_mem_nhdsWithin
  have hBad : ∀ᶠ ℓ : ℝ in 𝓝[>] 0, False := by
    filter_upwards [hPos,hBound,hLower,hU.eventually hSmall] with ℓ hℓ hBoundℓ hLowerℓ hSmallℓ
    have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
    have hc : 0 ≤ C/(2*B) := by positivity
    have h := (hLowerℓ.trans hSmallℓ).trans (mul_le_mul_of_nonneg_left hBoundℓ hc)
    have he : C/(2*B)*(B*Real.sqrt ℓ) = (C/2)*Real.sqrt ℓ := by field_simp
    rw [he] at h
    exact (not_le_of_gt (mul_lt_mul_of_pos_right (half_lt_self hC) hs)) h
  obtain ⟨_,hFalse⟩ := hBad.exists
  exact hFalse

end DufetelleMath.MathematicalFinance
