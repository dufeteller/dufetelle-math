/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Calibration.V5.ReciprocalTests

/-!
# Local weak derivatives under reciprocal substitution
-/

open MeasureTheory Set Real Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace LSV.Calibration.V5
noncomputable section


open LSV.Interval (Point Cylinder)
open scoped ContDiff
namespace CIRLoading
namespace Change

variable {g : ℝ} {κ : Measure ℝ} [SFinite κ]

def pull (hg : 0 < g) (w : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :=
  w (reciprocal g z.2) * f (plane hg z)

def vertical (g : ℝ) (w : ℝ → ℝ) (y : ℝ) := w y * (-(y^2/g^2))

theorem back (hg : 0 < g) (w : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    pull hg w f (plane hg z) = w z.2 * f z := by
  unfold pull
  rw [show (plane hg z).2 = reciprocal g z.2 from rfl,inv_all hg z.2,
    show plane hg (plane hg z) = z from (plane hg).left_inv z]

variable {f D : ℝ × ℝ → ℝ} {w : ℝ → ℝ} (hg : 0 < g)

include hg in
theorem cancel (hw : Weight w) (y : ℝ) : jac g y * vertical g w y = -w y := by
  by_cases hy : y = 0
  · simp [hy,vertical,image_eq_zero_of_notMem_tsupport hw.avoids]
  unfold jac vertical
  field_simp

theorem horizontal_weak (hw : Weight w) (h : HasWeakDirectionalDerivative f D (1,0))
    (hf : LocallyIntegrable (pull hg w f) volume)
    (hd : LocallyIntegrable (pull hg w D) volume) :
    HasWeakDirectionalDerivative (pull hg w f) (pull hg w D) (1,0) := by
  refine ⟨hf,hd,fun φ => ?_⟩
  rw [formula hg,formula hg (fun z => pull hg w f z * smoothTestDerivative (1,0) φ z)]
  refine Eq.trans ?_ ((h.2.2 ((hw.weighted g).test hg φ)).trans ?_)
  · apply integral_congr_ae
    apply ae_of_all
    intro z
    dsimp only
    erw [back,Weight.test_apply]
    ring
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  erw [back,Weight.dx]
  ring

theorem vertical_weak (hw : Weight w) (h : HasWeakDirectionalDerivative f D (0,1))
    (hf : LocallyIntegrable (pull hg w f) volume)
    (hd : LocallyIntegrable
      (pull hg (vertical g w) D + pull hg (vertical g (deriv w)) f) volume) :
    HasWeakDirectionalDerivative (pull hg w f)
      (pull hg (vertical g w) D + pull hg (vertical g (deriv w)) f) (0,1) := by
  refine ⟨hf,hd,fun φ => ?_⟩
  let ψ := hw.test hg φ
  let χ := hw.derivative.test hg φ
  have hi : Integrable (fun z => D z * ψ z) volume :=
    h.2.1.integrable_smul_right_of_hasCompactSupport ψ.property.1.continuous ψ.property.2
  have hj : Integrable (fun z => f z * χ z) volume :=
    h.1.integrable_smul_right_of_hasCompactSupport χ.property.1.continuous χ.property.2
  have hφ : ContDiff ℝ ∞ (smoothTestDerivative (0,1) φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hk : Integrable (fun z => pull hg w f z * smoothTestDerivative (0,1) φ z) volume :=
    hf.integrable_smul_right_of_hasCompactSupport
      hφ.continuous
      (φ.property.2.fderiv_apply ℝ (0,1))
  have hl : Integrable (fun z => jac g z.2 * (pull hg w f (plane hg z) *
      smoothTestDerivative (0,1) φ (plane hg z))) volume := by
    have hu := (planar hg).integrable_comp_of_integrable hk
    rw [integrable_withDensity_iff_integrable_smul' (jplane g)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hu
    simpa only [smul_eq_mul,ENNReal.toReal_ofReal (nonneg g _),Function.comp_apply] using hu
  rw [formula hg,formula hg (fun z => pull hg w f z * smoothTestDerivative (0,1) φ z)]
  have he := h.2.2 ψ
  have heq : (∫ z, f z * smoothTestDerivative (0,1) ψ z) =
      (∫ z, f z * χ z) - ∫ z : ℝ × ℝ, jac g z.2 * (pull hg w f (plane hg z) *
        smoothTestDerivative (0,1) φ (plane hg z)) := by
    rw [← integral_sub hj hl]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    dsimp only
    unfold ψ χ
    rw [Weight.dy,Weight.test_apply,back]
    ring
  have heq' : (∫ z, jac g z.2 * ((pull hg (vertical g w) D +
      pull hg (vertical g (deriv w)) f) (plane hg z)*φ (plane hg z))) =
      -((∫ z, D z * ψ z) + ∫ z, f z * χ z) := by
    rw [← integral_add hi hj,← integral_neg]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    dsimp only
    unfold ψ χ
    rw [Pi.add_apply,back,back,Weight.test_apply,Weight.test_apply,← mul_assoc,mul_add,
      ← mul_assoc,← mul_assoc,cancel hg hw,cancel hg hw.derivative]
    ring
  rw [heq',he,heq]
  ring

end Change
end CIRLoading

end
end LSV.Calibration.V5
