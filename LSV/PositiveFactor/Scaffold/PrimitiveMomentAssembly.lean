/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveM1
import LSV.PositiveFactor.Scaffold.InverseMoments
import LSV.PositiveFactor.Scaffold.PositiveMoments

/-! Instantiate the lot B estimates on the actual primitive value family.
The sole analytical input still open here is the derivation of the
ClassicalSourceDerivatives witnesses from P2–P4 (SectionDerivativeBridge).
No moment estimates of selected curves are postulated. -/
open MeasureTheory Set
set_option autoImplicit false
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston
variable {a : LocalVariance} {P : PositiveParameters}

theorem PositiveInput.selected_inverse_moments (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (p : ℝ) (hp : 0 < p) (hν : p < P.nu) :
    let G := F.selected law I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 a.T,
      Integrable (fun z : ℝ×ℝ => Real.exp (-p*z.2)) ((G n).curve.law t : Measure (ℝ×ℝ)) ∧
      (∫ z,Real.exp (-p*z.2) ∂((G n).curve.law t : Measure (ℝ×ℝ))) ≤ B := by
  intro G
  let C := auxiliaryCIR P.A P.B P.sPlus P.A_pos P.B_nonneg P.sPlus_pos P.feller
  have hC : C.nu = P.nu := auxiliaryCIR_nu P.A P.B P.sPlus P.A_pos P.B_nonneg P.sPlus_pos P.feller
  have hcmp (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 a.T) (z : ℝ) :=
    regularized_factor_comparison P.A P.B P.sPlus (F.mu (t,Real.exp z)) (F.s (t,Real.exp z)) (epsilon n) z
      P.B_nonneg (epsilon_pos n).le (F.s_pos t ht _ (Real.exp_pos z)).le
      (F.P2_values t ht _ (Real.exp_pos z)).2 (F.P1 t ht _ (Real.exp_pos z)).1
  exact family_inverse_moments a.T F.coefficients (fun _ => rfl) (fun _ => a.T_pos)
    1 zero_lt_one law I.factor_pos (clippedInitialLaw law) (fun _ => rfl)
    (fun n => (G n).curve) (fun n => (G n).fluxes)
    (positive_clipped_gaussian law I.factor_pos) C
    (fun n t ht z => (hcmp n t ht z).1) (fun n t ht z => (hcmp n t ht z).2)
    p hp (by rw [hC]; exact hν) (I.inverse_moments p hp hν)

theorem PositiveInput.selected_positive_moments (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (m : ℝ) (hm : 2 ≤ m) :
    let G := F.selected law I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 a.T,
      Integrable (fun z : ℝ×ℝ => Real.exp (m*z.2)) ((G n).curve.law t : Measure (ℝ×ℝ)) ∧
      (∫ z,Real.exp (m*z.2) ∂((G n).curve.law t : Measure (ℝ×ℝ))) ≤ B := by
  intro G
  let C := 2*m*P.Cmu+P.sPlus^2*(m^2-m)/2
  have hm0 : 0 ≤ m := by linarith
  have hm1 : 0 ≤ m^2-m := by nlinarith only [mul_nonneg hm0 (show 0 ≤ m-1 by linarith)]
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (by positivity) P.Cmu_nonneg)
    (div_nonneg (mul_nonneg (sq_nonneg _) hm1) (by norm_num))
  exact family_positive_moment a.T a.T_pos F.coefficients (fun _ => rfl) (fun _ => a.T_pos)
    1 zero_lt_one law I.factor_pos (clippedInitialLaw law) (fun _ => rfl)
    (fun n => (G n).curve) (fun n => (G n).fluxes)
    (positive_clipped_gaussian law I.factor_pos)
    (fun _ => P.Cmu) (fun _ => P.Cmu+P.sPlus^2/2)
    (fun _ => P.Cmu_nonneg) (fun _ => add_nonneg P.Cmu_nonneg (by positivity))
    (fun n t ht z => positiveLogDrift_abs _ _ _ _ _ z (epsilon_pos n).le
      (F.s_pos t ht _ (Real.exp_pos z)).le (F.P2_values t ht _ (Real.exp_pos z)).2
      P.Cmu_nonneg (F.P1 t ht _ (Real.exp_pos z)).2)
    m C hC (fun n t ht z => positive_power_generator_bound _ _ _ _ _ z m (epsilon_pos n).le
      (F.s_pos t ht _ (Real.exp_pos z)).le (F.P2_values t ht _ (Real.exp_pos z)).2
      P.Cmu_nonneg hm (F.P1 t ht _ (Real.exp_pos z)).2)
    (I.positive_moments m (by linarith))

end
end LSV.PositiveFactor.Scaffold
