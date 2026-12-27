/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.ScalarWeakBridge
import LSV.Classical.WeakGlobalTranslations

open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace LSV.FluxEstimates
noncomputable section

-- A tensor with an integrable auxiliary factor converts the scalar problem
-- to the existing planar translation theorem. Never lift f alone to L1(R²).
theorem tensor_integrable (f g : ℝ → ℝ) (hf : Integrable f volume)
    (hg : Integrable g volume) :
    Integrable (fun z : ℝ × ℝ => f z.1 * g z.2) (volume.prod volume) := by
  exact hf.mul_prod hg

theorem tensor_abs_mass (f g : ℝ → ℝ) (hf : Integrable f volume)
    (hg : Integrable g volume) :
    (∫ z : ℝ × ℝ, |f z.1*g z.2|) =
      (∫ x, |f x|)*(∫ y, |g y|) := by
  rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ (tensor_integrable f g hf hg).abs]
  simp only [abs_mul, integral_const_mul, integral_mul_const]

theorem tensor_weak_x (f D g : ℝ → ℝ) (hf : Integrable f volume)
    (hD : Integrable D volume) (hg : Integrable g volume)
    (hw : LSV.HasWeakScalarDerivative f D) :
    ∀ φ : LSV.smoothCompactTests,
      (∫ z : ℝ × ℝ, (D z.1*g z.2)*φ z) =
        -(∫ z : ℝ × ℝ, (f z.1*g z.2)*LSV.smoothTestDerivative (1,0) φ z) := by
  intro φ
  have hfi : Integrable (fun z : ℝ × ℝ => f z.1*g z.2) volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]; exact tensor_integrable f g hf hg
  have hDi : Integrable (fun z : ℝ × ℝ => D z.1*g z.2) volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]; exact tensor_integrable D g hD hg
  have hδs : ContDiff ℝ ∞ (LSV.smoothTestDerivative (1,0) φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hLi := LSV.local_test_integrable _ hDi.locallyIntegrable φ
  have hRi : Integrable (fun z : ℝ × ℝ => (f z.1*g z.2)*LSV.smoothTestDerivative (1,0) φ z) volume := by
    simpa only [mul_comm] using LSV.locally_integrable_compact_mul _
      (LSV.smoothTestDerivative (1,0) φ) hfi.locallyIntegrable hδs.continuous
      (φ.property.2.fderiv_apply ℝ (1,0))
  rw [Measure.volume_eq_prod ℝ ℝ] at hLi hRi ⊢
  rw [integral_prod_symm _ hLi, integral_prod_symm _ hRi, ← integral_neg]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by
    have hh := hw.2.2 (LSV.scalarTestSection φ y)
    simp_rw [LSV.scalarTestSection_derivative] at hh
    have eL : (fun x => D x*g y*φ (x,y)) =
        (fun x => g y*(D x*φ (x,y))) := by ext x; ring
    have eR : (fun x => f x*g y*LSV.smoothTestDerivative (1,0) φ (x,y)) =
        (fun x => g y*(f x*LSV.smoothTestDerivative (1,0) φ (x,y))) := by ext x; ring
    change (∫ x, D x * φ (x,y)) =
      -(∫ x, f x * LSV.smoothTestDerivative (1,0) φ (x,y)) at hh
    change (∫ x, D x * g y * φ (x,y)) =
      -(∫ x, f x * g y * LSV.smoothTestDerivative (1,0) φ (x,y))
    rw [eL,eR,integral_const_mul,integral_const_mul,hh,mul_neg])

-- The auxiliary g is internal proof data; choose scalarUnitTest in the wrapper.
-- No additional assumption on the actual density f is introduced.
theorem scalar_translation_via_tensor (f D g : ℝ → ℝ) (hf : Integrable f volume)
    (hD : Integrable D volume) (hg : Integrable g volume)
    (hgpos : 0 < ∫ y, |g y|) (hw : LSV.HasWeakScalarDerivative f D) (s : ℝ) :
    (∫ x, |f (x+s)-f x|) ≤ |s| *(∫ x, |D x|) := by
  let P : ℝ × ℝ → ℝ := fun z => f z.1*g z.2
  let Q : ℝ × ℝ → ℝ := fun z => D z.1*g z.2
  have hP : Integrable P volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]; exact tensor_integrable f g hf hg
  have hQ : Integrable Q volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]; exact tensor_integrable D g hD hg
  have hh := LSV.weak_global_L1_translation P Q (1,0) hP hQ
    (tensor_weak_x f D g hf hD hg hw) s
  have he : (fun z : ℝ × ℝ => P (z+s • (1,0))-P z) =
      (fun z => (f (z.1+s)-f z.1)*g z.2) := by
    funext z
    simp [P, Prod.fst_add, Prod.snd_add, smul_eq_mul, sub_mul]
  change (∫ z, |(fun w : ℝ × ℝ => P (w+s • (1,0))-P w) z|) ≤ _ at hh
  have hdif : Integrable (fun x => f (x+s) - f x) volume := (hf.comp_add_right s).sub hf
  rw [he, tensor_abs_mass _ _ hdif hg,
    show (∫ z, |Q z|) = (∫ x, |D x|)*(∫ y, |g y|) from tensor_abs_mass D g hD hg] at hh
  exact le_of_mul_le_mul_right (by simpa only [mul_assoc] using hh) hgpos

theorem scalar_translation (f D : ℝ → ℝ) (hf : Integrable f volume)
    (hD : Integrable D volume) (hw : LSV.HasWeakScalarDerivative f D) (s : ℝ) :
    (∫ x, |f (x+s)-f x|) ≤ |s| *(∫ x, |D x|) := by
  let g : ℝ → ℝ := LSV.scalarUnitTest
  have hg : Integrable g volume :=
    LSV.scalarUnitTest.property.1.continuous.integrable_of_hasCompactSupport
      LSV.scalarUnitTest.property.2
  have hh := norm_integral_le_integral_norm (μ := (volume : Measure ℝ)) g
  change ‖∫ y, LSV.scalarUnitTest y‖ ≤ ∫ y, ‖g y‖ at hh
  rw [LSV.scalarUnitTest_mass] at hh
  have hgpos : 0 < ∫ y, |g y| := by
    simp only [Real.norm_eq_abs, abs_one] at hh
    linarith
  exact scalar_translation_via_tensor f D g hf hD hg hgpos hw s
end
end LSV.FluxEstimates
