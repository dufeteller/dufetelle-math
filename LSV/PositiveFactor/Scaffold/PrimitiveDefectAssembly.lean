/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveMomentAssembly
import LSV.PositiveFactor.Scaffold.IntegratedDefect
import LSV.PositiveFactor.Scaffold.DefectBudget

/-! assemble the compensated defect with only admissible moments. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {a : LocalVariance} {P : PositiveParameters}
theorem PositiveInput.selected_integrated_defect (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hαν : 1+α < P.nu) :
    let G := F.selected law I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let Ω := compactTimeMeasure a.T ⊗ₘ narrowContinuousKernel Q.law Q.continuous
      (∫ w : ℝ×(ℝ×ℝ), epsilon n*Real.exp (-2*w.2.2) ∂Ω) ≤ B*(epsilon n)^α := by
  intro G
  obtain ⟨U,hU,hu⟩ := F.selected_inverse_moments law I hDer 1 zero_lt_one P.nu_gt_one
  obtain ⟨N,hN,hn⟩ := F.selected_inverse_moments law I hDer (1+α) (by linarith) hαν
  let C₀ := 1+∫ z,z.2^(-1:ℝ) ∂(law : Measure (ℝ×ℝ))
  have hC₀ : 0 ≤ C₀ := by
    apply add_nonneg zero_le_one
    exact integral_nonneg_of_ae (I.factor_pos.mono (fun _ hz => Real.rpow_nonneg hz.le _))
  let B := (C₀+P.B*(a.T*U)+P.sPlus^2*(a.T*N))/P.A
  refine ⟨B,div_nonneg (add_nonneg (add_nonneg hC₀ (mul_nonneg P.B_nonneg (mul_nonneg a.T_pos.le hU)))
    (mul_nonneg (sq_nonneg _) (mul_nonneg a.T_pos.le hN))) P.A_pos.le,?_⟩
  intro n Q Ω
  have hgauss := positive_clipped_gaussian law I.factor_pos n
  have h₀ := (I.clipped_inverse 1 zero_lt_one P.nu_gt_one n).2
  have h₁ := curve_occupation_exponential_bound Q (by norm_num) hgauss (-1) U
    (fun t ht => (hu n t ht).2)
  have h₂ := curve_occupation_exponential_bound Q (by norm_num) hgauss (-(1+α)) N
    (fun t ht => (hn n t ht).2)
  have hD := curve_inverse_square_defect Q (G n).fluxes (by norm_num) hgauss
    P.Cmu (P.Cmu+P.sPlus^2/2) P.Cmu_nonneg (add_nonneg P.Cmu_nonneg (by positivity))
    (fun t ht z => positiveLogDrift_abs _ _ _ _ _ z (epsilon_pos n).le
      (F.s_pos t ht _ (Real.exp_pos z)).le (F.P2_values t ht _ (Real.exp_pos z)).2
      P.Cmu_nonneg (F.P1 t ht _ (Real.exp_pos z)).2)
    P.A P.B P.sPlus (epsilon n) α (epsilon_pos n)
    (fun t ht z => positive_inverse_defect_source P.A P.B P.sPlus
      (F.mu (t,Real.exp z)) (F.s (t,Real.exp z)) (epsilon n) α z
      (epsilon_pos n) hα.le hα1 (F.s_pos t ht _ (Real.exp_pos z)).le
      (F.P2_values t ht _ (Real.exp_pos z)).2 (F.P1 t ht _ (Real.exp_pos z)).1)
  exact defect_rate P.A P.B P.sPlus (epsilon n) α _ _ _ _ C₀ (a.T*U) (a.T*N)
    P.A_pos P.B_nonneg (epsilon_pos n) (positive_epsilon_le_one n) hα.le hα1
    hC₀ (mul_nonneg a.T_pos.le hU) h₀ h₁ h₂ hD

end
end LSV.PositiveFactor.Scaffold
