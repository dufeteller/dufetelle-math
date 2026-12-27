/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.UniformMoments
import LSV.PositiveFactor.Scaffold.FixedCurveMoments
import LSV.PositiveFactor.Scaffold.LaplaceComparison
import LSV.Classical.WholeSpaceCoefficientOccupation

/-! Generic fixed-index tools for the positive-factor branch. Adapted from the
existing Heston proofs; no modifications to their declarations. -/
open MeasureTheory ProbabilityTheory Set Filter Polynomial
open scoped Topology ContDiff Polynomial BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation

private theorem inverse_exp_power (p z : ℝ) :
    (1 / Real.exp z) ^ p = Real.exp (-p * z) := by
  rw [one_div, ← Real.exp_neg, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  congr 1
  ring

private theorem inverse_affine_scale (P : CIRParameters) (p t z : ℝ) :
    (2 / (Real.exp z * Real.exp (-P.kappa * t))) ^ p =
      (2 : ℝ) ^ p * Real.exp (P.kappa * p * t) * Real.exp (-p * z) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.log_div (by norm_num) (by positivity), Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- Uniform inverse moments for a family of actual G0 curves. The initial
laws are precisely the existing clipped joint laws, and only the auxiliary
comparison parameters are CIR. All Laplace and Gamma arguments are proved
here, with no supplied uniform inverse-moment bound. -/
theorem family_inverse_moments
    (T : ℝ) (d : ℕ → OriginalLSVCoefficientValues)
    (horizon : ∀ n, (d n).T = T) (hT : ∀ n, 0 < (d n).T)
    (lam : ℝ) (hlampos : 0 < lam)
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (initial : ℕ → ProbabilityMeasure (ℝ × ℝ))
    (initial_eq : ∀ n, clippedInitialLaw μ n = initial n)
    (Q : ∀ n, (d n).WholeSpaceDensityCurve (hT n) lam hlampos.le (initial n))
    (H : ∀ n, OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes (Q n))
    (hGaussian : ∀ n, Integrable (fun z : ℝ × ℝ => Real.exp (2 * lam * z.2^2))
      (initial n : Measure (ℝ × ℝ)))
    (P : CIRParameters)
    (hDrift : ∀ n t, t ∈ Icc 0 (d n).T → ∀ z : ℝ,
      P.kappa * (P.theta - Real.exp z) ≤ Real.exp z * ((d n).b (t,z) + (d n).eta (t,z)^2/2))
    (hVariance : ∀ n t, t ∈ Icc 0 (d n).T → ∀ z : ℝ,
      (Real.exp z)^2 * (d n).eta (t,z)^2 ≤ P.xi^2 * Real.exp z)
    (p : ℝ) (hp : 0 < p) (hν : p < P.nu)
    (hi : Integrable (fun z : ℝ × ℝ => z.2 ^ (-p)) (μ : Measure (ℝ × ℝ))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      Integrable (fun z : ℝ × ℝ => Real.exp (-p * z.2)) ((Q n).law t : Measure (ℝ × ℝ)) ∧
      (∫ z, Real.exp (-p * z.2) ∂((Q n).law t : Measure (ℝ × ℝ))) ≤ B := by
  let m₀ := 1 + ∫ z : ℝ × ℝ, z.2 ^ (-p) ∂(μ : Measure (ℝ × ℝ))
  have hm₀ : 0 ≤ m₀ := add_nonneg zero_le_one
    (integral_nonneg_of_ae (hpos.mono (fun _ hz => Real.rpow_nonneg hz.le _)))
  let C := Real.Gamma p + p ^ p * Real.exp (-p) / (P.nu - p)
  let scale := (2 : ℝ) ^ p * Real.exp (P.kappa * p * T)
  have hC : 0 ≤ C := by
    dsimp [C]
    have hgap := sub_pos.mpr hν
    positivity
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hΓ := Real.Gamma_pos_of_pos hp
  let B := max m₀ ((C / Real.Gamma p) * scale * m₀)
  refine ⟨B, hm₀.trans (le_max_left _ _), ?_⟩
  intro n t ht
  let Cn := Q n
  let μt : Measure (ℝ × ℝ) := Cn.law t
  let μ₀ : Measure (ℝ × ℝ) := initial n
  let Y := fun z : ℝ × ℝ => Real.exp z.2
  let D := fun z : ℝ × ℝ => Y z * Real.exp (-P.kappa * t)
  obtain ⟨_, _, hMom⟩ := curve_factor_exponential_moment Cn hlampos (hGaussian n) (-p)
  let I := initial_log_approximation μ hpos
  have hi₀ := I.moments (-p) hi n
  rw [I.actual n] at hi₀
  rw [initial_eq n] at hi₀
  have ht' : t ∈ Icc 0 (d n).T := by simpa only [horizon n] using ht
  refine ⟨(hMom t ht').1, ?_⟩
  rcases eq_or_lt_of_le ht.1 with hzero | htpos
  · rw [← hzero, Cn.initial]
    exact hi₀.2.trans (le_max_left _ _)
  have hiY : Integrable (fun z => (1 / Y z) ^ p) μt := by
    simp_rw [Y, inverse_exp_power]
    exact (hMom t ht').1
  let scale_t := (2 : ℝ) ^ p * Real.exp (P.kappa * p * t)
  have hscale_t : 0 ≤ scale_t := by dsimp [scale_t]; positivity
  have hDscaled : (fun z => (2 / D z) ^ p) =
      fun z : ℝ × ℝ => scale_t * Real.exp (-p * z.2) := by
    funext z
    exact inverse_affine_scale P p t z.2
  have hiD : Integrable (fun z => (2 / D z) ^ p) μ₀ := by
    rw [hDscaled]
    exact hi₀.1.const_mul _
  have hY : ∀ z, 0 < Y z := fun _ => Real.exp_pos _
  have hD : ∀ z, 0 < D z := fun z => mul_pos (hY z) (Real.exp_pos _)
  have hmY : Measurable Y := by dsimp [Y]; fun_prop
  have hmD : Measurable D := hmY.mul_const _
  let a := cirC P.kappa P.xi t
  have ha : 0 < a := cirC_positive P.kappa P.xi t P.kappa_pos P.xi_pos htpos
  have hcomp (freq : ℝ) (hf : 0 < freq) :
      (∫ z, Real.exp (-(Y z * freq)) ∂μt) ≤
        ∫ z, laplaceKernel a (D z) P.nu freq ∂μ₀ := by
    have hh := curve_laplace_comparison Cn (H n) P (hDrift n) (hVariance n) t freq ht' hf.le
    have he : (fun z : ℝ × ℝ => Real.exp (-freq * Real.exp z.2)) =
        fun z => Real.exp (-(Y z * freq)) := by
      funext z
      dsimp [Y]
      rw [neg_mul, mul_comm freq]
    rw [he] at hh
    exact hh.trans_eq (integral_congr_ae (ae_of_all _ (fun z =>
      cirPhi_kernel P.kappa P.xi P.nu freq t (Y z) P.kappa_pos hf.le ht.1)))
  have hb := inverse_moment_from_laplace μ₀ μt Y D a P.nu p ha hp hν hY hD hmY hmD hiY hiD hcomp
  have hI : (∫ z, (1 / Y z) ^ p ∂μt) =
      ∫ z, Real.exp (-p * z.2) ∂μt := by simp_rw [Y, inverse_exp_power]
  rw [hI, hDscaled, integral_const_mul] at hb
  have hst : scale_t ≤ scale := by
    have hκp : 0 ≤ P.kappa * p := mul_nonneg P.kappa_pos.le hp.le
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hκp))
      (Real.rpow_nonneg (by norm_num) _)
  calc
    _ ≤ C * (scale_t * (∫ z, Real.exp (-p * z.2) ∂μ₀)) / Real.Gamma p := by
      apply (le_div_iff₀ hΓ).2
      simpa only [C, mul_comm (Real.Gamma p)] using hb
    _ ≤ (C / Real.Gamma p) * scale * m₀ := by
      have hh := mul_le_mul hst hi₀.2 (integral_nonneg (fun _ => (Real.exp_pos _).le)) hscale
      have hn := mul_le_mul_of_nonneg_left hh hC
      simpa only [mul_assoc, div_eq_mul_inv, mul_left_comm (Real.Gamma p)⁻¹,
        mul_comm (Real.Gamma p)⁻¹] using div_le_div_of_nonneg_right hn hΓ.le
    _ ≤ B := le_max_right _ _


end
end LSV.PositiveFactor.Scaffold
