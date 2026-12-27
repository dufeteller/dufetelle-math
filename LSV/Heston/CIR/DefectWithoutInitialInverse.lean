/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Heston.CIR.RegularizationDefect
import LSV.Heston.CIR.InverseMomentOccupation

/-! Vanishing integrated regularisation defects for arbitrary positive
initial factors. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

namespace LSV.Heston
noncomputable section

open HestonPreparation

private theorem scale_inverse_power (e a z : ℝ) (he : 0 ≤ e) :
    e^a * Real.exp (-a*z) = (e/Real.exp z)^a := by
  rw [Real.div_rpow he (Real.exp_pos _).le, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    show -a*z = -(z*a) by ring, Real.exp_neg, div_eq_mul_inv]

/-- The compensated inverse-square defect vanishes on the selected
occupation measures under positivity of the original factor law. -/
theorem cir_integrated_defect_tendsto
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    let Ω := fun n => compactTimeMeasure A.T ⊗ₘ
      narrowContinuousKernel (G n).curve.law (G n).curve.continuous
    (∀ n, Integrable (fun w : ℝ × (ℝ × ℝ) => epsilon n * Real.exp (-2*w.2.2)) (Ω n)) ∧
    Tendsto (fun n => ∫ w : ℝ × (ℝ × ℝ), epsilon n * Real.exp (-2*w.2.2) ∂(Ω n))
      atTop (𝓝 0) := by
  intro G Ω
  let α := cirDefectExponent P
  obtain ⟨ha, ha₁, haν⟩ := cirDefectExponent_bounds P
  obtain ⟨B,hB,hBnd⟩ := cir_inverse_moment_occupation A P μ hpos hprice (1+α)
    (by change 0<α at ha; linarith) haν
  let J := fun n c => ∫ w : ℝ × (ℝ × ℝ), Real.exp (c*w.2.2) ∂(Ω n)
  let R := fun (n : ℕ) (a : ℝ) => ∫ z, (epsilon n/Real.exp z.2)^a ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ))
  have hi (n : ℕ) (c : ℝ) : Integrable (fun w : ℝ × (ℝ × ℝ) => Real.exp (c*w.2.2)) (Ω n) :=
    fixed_approximation_factor_exponential_occupation (G n) hpos c
  have hscale (n : ℕ) (a : ℝ) :
      epsilon n^a * (∫ z, Real.exp (-a*z.2) ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ))) = R n a := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ (fun z => scale_inverse_power _ _ _ (epsilon_pos n).le))
  have hscaled (n : ℕ) : epsilon n^α * J n (-(1+α)) ≤ B * R n α := by
    have hh : J n (-(1+α)) ≤ B * (∫ z, Real.exp (-α*z.2) ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ))) := by
      simpa only [add_sub_cancel_left] using hBnd n
    calc
      _ ≤ epsilon n^α * (B * (∫ z, Real.exp (-α*z.2) ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ)))) :=
        mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (epsilon_pos n).le _)
      _ = _ := by rw [mul_left_comm, hscale]
  have h₀ (n : ℕ) : J n 0 = A.T := by
    dsimp [J]
    rw [Measure.integral_compProd (hi n 0)]
    simp [compactTimeMeasure, integral_const, measureReal_def, Real.volume_Icc, A.T_pos.le]
  have hcompare (n : ℕ) : J n (-1) ≤ A.T + J n (-(1+α)) := by
    rw [← h₀ n, show J n 0 + J n (-(1+α)) =
        ∫ w : ℝ × (ℝ × ℝ), (Real.exp (0*w.2.2)+Real.exp (-(1+α)*w.2.2)) ∂(Ω n) by
      exact (integral_add (hi n 0) (hi n (-(1+α)))).symm]
    apply integral_mono (hi n _) ((hi n 0).add (hi n _))
    intro w
    simp only [zero_mul, Real.exp_zero]
    by_cases hz : 0 ≤ w.2.2
    · have h : Real.exp (-1*w.2.2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      exact h.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · have hh := mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_ge hz)
      have h := Real.exp_le_exp.mpr (show -1*w.2.2 ≤ -(1+α)*w.2.2 by
        change 0 < α at ha
        change α * w.2.2 ≤ 0 at hh
        nlinarith only [hh])
      exact h.trans (le_add_of_nonneg_left zero_le_one)
  have hε : Tendsto epsilon atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0)
    simpa only [one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0))
  have hR₁ : Tendsto (fun n => R n 1) atTop (𝓝 0) :=
    clippedInitial_scaled_inverse_tendsto μ 1 zero_lt_one
  have hRα : Tendsto (fun n => R n α) atTop (𝓝 0) :=
    clippedInitial_scaled_inverse_tendsto μ α ha
  have hκθ := mul_pos P.kappa_pos P.theta_pos
  let U := fun n => (R n 1 + P.kappa*(epsilon n*A.T+B*R n α) +
    P.xi^2*(B*R n α))/(P.kappa*P.theta)
  have hU : Tendsto U atTop (𝓝 0) := by
    simpa only [U,mul_zero,zero_mul,zero_add,zero_div] using
      ((hR₁.add (((hε.mul_const A.T).add (hRα.const_mul B)).const_mul P.kappa)).add
        ((hRα.const_mul B).const_mul (P.xi^2))).div_const (P.kappa*P.theta)
  refine ⟨fun n => (hi n (-2)).const_mul _, ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU
    (fun n => integral_nonneg (fun _ => mul_nonneg (epsilon_pos n).le (Real.exp_pos _).le))
  intro n
  apply (le_div_iff₀ hκθ).mpr
  rw [mul_comm _ (P.kappa*P.theta)]
  have he := epsilon_pos n
  have he₁ : epsilon n ≤ 1 := by
    unfold epsilon
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have her : epsilon n ≤ epsilon n^α := Real.self_le_rpow_of_le_one he.le he₁ ha₁
  have hb₁ := mul_le_mul_of_nonneg_left (hcompare n) he.le
  have hb₂ := mul_le_mul_of_nonneg_right her
    (show 0 ≤ J n (-(1+α)) from integral_nonneg (fun _ => (Real.exp_pos _).le))
  have hK : epsilon n*J n (-1) ≤ epsilon n*A.T+B*R n α := by
    nlinarith only [hb₁,hb₂,hscaled n]
  have hraw := cir_inverse_square_defect_bound A P μ hpos hprice n
  change P.kappa*P.theta*(∫ w : ℝ × (ℝ × ℝ), epsilon n * Real.exp (-2*w.2.2) ∂(Ω n)) ≤
    epsilon n * (∫ z, Real.exp (-1*z.2) ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ))) +
    P.kappa*epsilon n*J n (-1) + P.xi^2*epsilon n^α*J n (-(1+α)) at hraw
  have hinit : epsilon n * (∫ z, Real.exp (-1*z.2)
      ∂(clippedInitialLaw μ n : Measure (ℝ × ℝ))) = R n 1 := by
    simpa only [Real.rpow_one] using hscale n 1
  rw [hinit] at hraw
  nlinarith only [hraw, mul_le_mul_of_nonneg_left hK P.kappa_pos.le,
    mul_le_mul_of_nonneg_left (hscaled n) (sq_nonneg P.xi)]

/-- Both regularisation errors vanish in occupation L¹. No inverse moment
of the original factor law is needed. -/
theorem cir_log_coefficient_defect_tendsto_of_positive_initial
    (A : LocalVariance) (P : CIRParameters) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hpos : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), 0 < z.2)
    (hprice : Integrable (fun z : ℝ × ℝ => Real.exp z.1) (μ : Measure (ℝ × ℝ))) :
    let G := g0_approximation_family A P μ hpos hprice
    let Ω := fun n => compactTimeMeasure A.T ⊗ₘ
      narrowContinuousKernel (G n).curve.law (G n).curve.continuous
    (∀ n, Integrable (fun w : ℝ × (ℝ × ℝ) => cirLogCoefficientDefect P n w.2.2) (Ω n)) ∧
    Tendsto (fun n => ∫ w : ℝ × (ℝ × ℝ), cirLogCoefficientDefect P n w.2.2 ∂(Ω n))
      atTop (𝓝 0) := by
  obtain ⟨hi,hJ⟩ := cir_integrated_defect_tendsto A P μ hpos hprice
  exact cir_log_coefficient_defect_of_inverse_square_tendsto A P μ hpos hprice hi hJ

end
end LSV.Heston
