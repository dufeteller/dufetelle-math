/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.PositiveFactor.Scaffold.PrimitiveMomentAssembly
import LSV.PositiveFactor.Scaffold.PeriodicMomentBridge

/-! real signed exponential orders and actual periodic tails. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LSV.PositiveFactor.Scaffold
noncomputable section
open LSV.Heston LSV.HestonPreparation OriginalLSVCoefficientValues
variable {a : LocalVariance} {P : PositiveParameters}
theorem PositiveInput.selected_signed_moments (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (r : ℝ) (hr : -P.nu < r) :
    let G := F.selected law I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∀ t ∈ Icc 0 a.T,
      Integrable (fun z : ℝ×ℝ => Real.exp (r*z.2)) ((G n).curve.law t : Measure (ℝ×ℝ)) ∧
      (∫ z,Real.exp (r*z.2) ∂((G n).curve.law t : Measure (ℝ×ℝ))) ≤ B := by
  intro G
  by_cases hn : r < 0
  · obtain ⟨B,hB,h⟩ := F.selected_inverse_moments law I hDer (-r) (by linarith) (by linarith)
    exact ⟨B,hB,by simpa only [neg_neg] using h⟩
  · let m := max 2 r
    obtain ⟨B,hB,h⟩ := F.selected_positive_moments law I hDer m (le_max_left _ _)
    refine ⟨1+B,by positivity,?_⟩
    intro n t ht
    obtain ⟨hi,hb⟩ := h n t ht
    let μ := ((G n).curve.law t : Measure (ℝ×ℝ))
    have hdom (z : ℝ×ℝ) : Real.exp (r*z.2) ≤ 1+Real.exp (m*z.2) := by
      by_cases hz : 0 ≤ z.2
      · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right 2 r) hz)).trans
          (le_add_of_nonneg_left zero_le_one)
      · have hh : r*z.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hn) (le_of_not_ge hz)
        exact ((Real.exp_le_exp.mpr hh).trans_eq Real.exp_zero).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hd : Integrable (fun z : ℝ×ℝ => 1+Real.exp (m*z.2)) μ := (integrable_const 1).add hi
    have hir : Integrable (fun z : ℝ×ℝ => Real.exp (r*z.2)) μ := by
      apply hd.mono' (by fun_prop)
      exact ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hdom z)
    refine ⟨hir,(integral_mono_ae hir hd (ae_of_all _ hdom)).trans ?_⟩
    rw [integral_add (integrable_const 1) hi]
    simpa only [integral_const,probReal_univ,one_smul] using add_le_add_right hb 1

theorem PositiveInput.periodic_signed_moments (F : PositiveInput a P)
    (law : ProbabilityMeasure (ℝ×ℝ)) (I : PositiveInitialData P law)
    (hDer : ∀ n, (F.coefficients n).ClassicalSourceDerivatives)
    (r : ℝ) (hr : -P.nu < r) :
    let G := F.selected law I hDer
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let Q := (G n).curve
      let d := F.coefficients n
      ∃ j₀ : ℕ, ∀ j ≥ j₀,
        let p := d.periodicEntropyFamilyDensity a.T_pos 1 (by norm_num)
          (clippedInitialLaw law n) (Q.subsequence j)
        ∀ᵐ t ∂compactTimeMeasure a.T,
          Integrable (fun z : ℝ×ℝ => Real.exp (r*z.2)*p (t,z)) volume ∧
          (∫ z, Real.exp (r*z.2)*p (t,z) ∂volume) ≤ B := by
  intro G
  obtain ⟨B,hB,h⟩ := F.selected_signed_moments law I hDer r hr
  refine ⟨B+1,by positivity,?_⟩
  intro n Q d
  exact positive_fixed_density_moment_tail Q (positive_clipped_gaussian law I.factor_pos n)
    r B (fun t => (h n t t.property).2)

end
end LSV.PositiveFactor.Scaffold
