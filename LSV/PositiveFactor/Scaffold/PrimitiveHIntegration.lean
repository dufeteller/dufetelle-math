/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveDefectAssembly
import LSV.PositiveFactor.Scaffold.PrimitiveSignedMoments
import LSV.PositiveFactor.Scaffold.EntropyMomentEnvelope

/-! integrate the genuine source under its own occupation law.
The only additional premise is the uniform pointwise envelope; it must
be deduced from the directional representatives of P2–P4. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {a : LocalVariance} {P : PositiveParameters}

theorem PositiveInput.selected_H_integrated_of_pointwise (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (C : ℝ) (hC : 0 ≤ C)
    (hpoint : ∀ n : ℕ, ∀ᵐ w ∂(compactTimeMeasure a.T).prod (volume : Measure (ℝ×ℝ)),
      positiveLogEntropyH (F.coefficients n) (hDer n) w ≤
        C*(1+Real.exp ((1+2*P.lambda)*w.2.2)+Real.exp ((2*P.d)*w.2.2)+
          Real.exp (-1*w.2.2)+epsilon n*Real.exp (-2*w.2.2))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      (∫ w, positiveLogEntropyH (F.coefficients n) (hDer n) w * (F.selected law I hDer n).curve.density w
        ∂(compactTimeMeasure a.T).prod (volume : Measure (ℝ×ℝ))) ≤ B := by
  let G := F.selected law I hDer
  let α := min 1 ((P.nu-1)/2)
  have hα : 0 < α := lt_min zero_lt_one (by linarith [P.nu_gt_one])
  have hα1 : α ≤ 1 := min_le_left _ _
  have hαν : 1+α < P.nu := by linarith [min_le_right 1 ((P.nu-1)/2),P.nu_gt_one]
  obtain ⟨U,hU,hu⟩ := F.selected_signed_moments law I hDer (1+2*P.lambda)
    (by linarith [P.lambda_nonneg,P.nu_gt_one])
  obtain ⟨V,hV,hv⟩ := F.selected_signed_moments law I hDer (2*P.d)
    (by linarith [P.d_nonneg,P.nu_gt_one])
  obtain ⟨N,hN,hn⟩ := F.selected_inverse_moments law I hDer 1 zero_lt_one P.nu_gt_one
  obtain ⟨D,hD,hd⟩ := F.selected_integrated_defect law I hDer α hα hα1 hαν
  let B := C*(a.T+a.T*U+a.T*V+a.T*N+D)
  refine ⟨B,mul_nonneg hC (by have := a.T_pos; positivity),?_⟩
  intro n
  let Q := (G n).curve
  let m := (compactTimeMeasure a.T).prod (volume : Measure (ℝ×ℝ))
  let Ω := compactTimeMeasure a.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
  let H := positiveLogEntropyH (F.coefficients n) (hDer n)
  let f₁ := fun w : CoefficientSpace => Real.exp ((1+2*P.lambda)*w.2.2)
  let f₂ := fun w : CoefficientSpace => Real.exp ((2*P.d)*w.2.2)
  let f₃ := fun w : CoefficientSpace => Real.exp (-1*w.2.2)
  let f₄ := fun w : CoefficientSpace => epsilon n*Real.exp (-2*w.2.2)
  have hrep : Ω = m.withDensity (fun w => ENNReal.ofReal (Q.density w)) := Q.occupation
  have hAC : Ω ≪ m := by
    rw [hrep]
    exact withDensity_absolutelyContinuous m (fun w => ENNReal.ofReal (Q.density w))
  have hgauss := positive_clipped_gaussian law I.factor_pos n
  have hi₁ : Integrable f₁ Ω := curve_factor_exponential_occupation Q (by norm_num) hgauss (1+2*P.lambda)
  have hi₂ : Integrable f₂ Ω := curve_factor_exponential_occupation Q (by norm_num) hgauss (2*P.d)
  have hi₃ : Integrable f₃ Ω := curve_factor_exponential_occupation Q (by norm_num) hgauss (-1)
  have hi₄ : Integrable f₄ Ω := (curve_factor_exponential_occupation Q (by norm_num) hgauss (-2)).const_mul (epsilon n)
  have hc : Integrable (fun _ : CoefficientSpace => (1:ℝ)) Ω := integrable_const 1
  have hH0 : ∀ᵐ w ∂Ω, 0 ≤ H w := ae_of_all _ (fun w => by dsimp [H,positiveLogEntropyH]; positivity)
  have hb := positive_integrated_H_envelope Ω H f₁ f₂ f₃ f₄ C hC hi₁ hi₂ hi₃ hi₄ hc
    (positiveLogEntropyH_measurable _ _).aestronglyMeasurable hH0 (hAC.ae_le (hpoint n))
  have h₁ := curve_occupation_exponential_bound Q (by norm_num) hgauss (1+2*P.lambda) U
    (fun t ht => (hu n t ht).2)
  have h₂ := curve_occupation_exponential_bound Q (by norm_num) hgauss (2*P.d) V
    (fun t ht => (hv n t ht).2)
  have h₃ := curve_occupation_exponential_bound Q (by norm_num) hgauss (-1) N
    (fun t ht => (hn n t ht).2)
  have h₄ : (∫ w,f₄ w ∂Ω) ≤ D := (hd n).trans
    (mul_le_of_le_one_right hD (Real.rpow_le_one (epsilon_pos n).le (positive_epsilon_le_one n) hα.le))
  have hconst : (∫ _ : CoefficientSpace,(1:ℝ) ∂Ω) = a.T := by
    change (∫ _ : CoefficientSpace,(1:ℝ) ∂(compactTimeMeasure a.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous)) = a.T
    rw [Measure.integral_compProd (integrable_const 1)]
    simp [compactTimeMeasure, integral_const, measureReal_def, Real.volume_Icc, a.T_pos.le,
      narrowContinuousKernel]
  have hfin : (∫ w,H w ∂Ω) ≤ B := hb.2.trans (mul_le_mul_of_nonneg_left
    (by
      rw [hconst]
      exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl h₁) h₂) h₃) h₄) hC)
  rw [hrep,integral_withDensity_ofReal m Q.density Q.measurable.aemeasurable
    (ae_of_all _ Q.nonnegative)] at hfin
  simpa only [smul_eq_mul,mul_comm,H,Q,G,m] using hfin

end
end LSV.PositiveFactor.Scaffold
