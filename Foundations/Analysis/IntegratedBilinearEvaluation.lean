/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A bilinear price functional from a measurable integrable family of operator evaluations. -/

open MeasureTheory

set_option autoImplicit false
set_option Elab.async false

namespace DufetelleMath.Analysis

variable {α H : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedSpace ℝ H]

local notation "Op" => (H →L[ℝ] H)

/-- Integrate evaluations, without assuming operator-norm measurability.
The first mark is contractive and the terminal test has an integrable bound. -/
theorem exists_integratedBilinearEvaluation {μ : Measure α}
    (M : α → Op) (L : α → H →L[ℝ] ℝ) (g : α → ℝ)
    (hg : Integrable g μ) (h₀ : ∀ t, 0 ≤ g t)
    (hm : ∀ t, ‖M t‖ ≤ 1) (hl : ∀ t x, ‖L t x‖ ≤ g t * ‖x‖)
    (h : ∀ (x : H) (Z : Op), AEStronglyMeasurable (fun t => L t (Z (M t x))) μ) :
    ∃ B : H →L[ℝ] Op →L[ℝ] ℝ, ∀ x (Z : Op),
      ‖B x Z‖ ≤ (∫ t, g t ∂μ)*‖x‖*‖Z‖ ∧ Integrable (fun t => L t (Z (M t x))) μ ∧ B x Z = ∫ t, L t (Z (M t x)) ∂μ := by
  let f (x : H) (Z : Op) := fun t => L t (Z (M t x))
  have hb (x : H) (Z : Op) (t : α) : ‖f x Z t‖ ≤ g t * ‖x‖ * ‖Z‖ := by
    have hu := ((M t).le_of_opNorm_le (hm t) x).trans_eq (one_mul _)
    refine (hl t _).trans ?_
    rw [mul_assoc,mul_comm ‖x‖]
    exact mul_le_mul_of_nonneg_left ((Z.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) (h₀ t)
  have hi (x : H) (Z : Op) : Integrable (f x Z) μ :=
    ((hg.mul_const ‖x‖).mul_const ‖Z‖).mono' (h x Z) (ae_of_all _ (hb x Z))
  let F : H →ₗ[ℝ] Op →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x Z => ∫ t, f x Z t ∂μ)
      (fun x y Z => by
        simp only [f,map_add]
        exact integral_add (hi x Z) (hi y Z))
      (fun a x Z => by simp only [f,map_smul,integral_smul])
      (fun x Z W => by
        simp only [f,add_apply,map_add]
        exact integral_add (hi x Z) (hi x W))
      (fun a x Z => by simp only [f,smul_apply,map_smul,integral_smul])
  have he (x : H) (Z : Op) : ‖F x Z‖ ≤ (∫ t, g t ∂μ) * ‖x‖ * ‖Z‖ := by
    change ‖∫ t, f x Z t ∂μ‖ ≤ _
    rw [← integral_mul_const,← integral_mul_const]
    exact (norm_integral_le_integral_norm _).trans (integral_mono (hi x Z).norm
      ((hg.mul_const ‖x‖).mul_const ‖Z‖) (hb x Z))
  exact ⟨F.mkContinuous₂ _ he,fun x Z => ⟨he x Z,hi x Z,rfl⟩⟩

end DufetelleMath.Analysis
