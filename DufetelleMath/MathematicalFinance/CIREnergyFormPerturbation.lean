/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm

/-! A product estimate for perturbations of the weighted CIR energy form. -/

open InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace DufetelleMath.MathematicalFinance

noncomputable local instance cirPerturbationGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPerturbationGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirPerturbationFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {ν rate : ℝ} {μ : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure μ]

local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)

/-- A flux paired with one test coordinate has form norm bounded by the
product of their operator norms. -/
theorem norm_cirEnergyFluxForm_single_le (F X : V →L[ℝ] H) :
    ‖cirEnergyFluxForm F 0 X 0‖ ≤ ‖F‖*‖X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖⟪F u,X v⟫_ℝ+⟪(0 : H),0⟫_ℝ‖ ≤ _
  rw [inner_zero_left,add_zero,Real.norm_eq_abs]
  calc
    _ ≤ ‖F u‖*‖X v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖F‖*‖u‖)*(‖X‖*‖v‖) :=
      mul_le_mul (F.le_opNorm u) (X.le_opNorm v) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Perturbing the horizontal current, the two test coordinates and the
reaction gives an operator-norm estimate with one product per term. -/
theorem norm_cirEnergyFluxReactionForm_sub_le
    (F₀ F₁ G X₀ X₁ Y₀ Y₁ Q₀ Q₁ S : V →L[ℝ] H) :
    ‖(cirEnergyFluxForm F₁ G X₁ Y₁+cirEnergyFluxForm Q₁ 0 S 0)-
      (cirEnergyFluxForm F₀ G X₀ Y₀+cirEnergyFluxForm Q₀ 0 S 0)‖ ≤
      ‖F₁-F₀‖*‖X₁‖+‖F₀‖*‖X₁-X₀‖+‖G‖*‖Y₁-Y₀‖+‖Q₁-Q₀‖*‖S‖ := by
  let A := cirEnergyFluxForm F₁ G X₁ Y₁+cirEnergyFluxForm Q₁ 0 S 0
  let B := cirEnergyFluxForm F₀ G X₀ Y₀+cirEnergyFluxForm Q₀ 0 S 0
  let D₁ := cirEnergyFluxForm (F₁-F₀) 0 X₁ 0
  let D₂ := cirEnergyFluxForm F₀ 0 (X₁-X₀) 0
  let D₃ := cirEnergyFluxForm G 0 (Y₁-Y₀) 0
  let D₄ := cirEnergyFluxForm (Q₁-Q₀) 0 S 0
  have he : A-B = D₁+D₂+D₃+D₄ := by
    ext u v : 2
    change ((⟪F₁ u,X₁ v⟫_ℝ+⟪G u,Y₁ v⟫_ℝ)+(⟪Q₁ u,S v⟫_ℝ+⟪(0 : H),0⟫_ℝ))-
        ((⟪F₀ u,X₀ v⟫_ℝ+⟪G u,Y₀ v⟫_ℝ)+(⟪Q₀ u,S v⟫_ℝ+⟪(0 : H),0⟫_ℝ)) =
      (⟪F₁ u-F₀ u,X₁ v⟫_ℝ+⟪(0 : H),0⟫_ℝ)+(⟪F₀ u,X₁ v-X₀ v⟫_ℝ+⟪(0 : H),0⟫_ℝ)+
        (⟪G u,Y₁ v-Y₀ v⟫_ℝ+⟪(0 : H),0⟫_ℝ)+(⟪Q₁ u-Q₀ u,S v⟫_ℝ+⟪(0 : H),0⟫_ℝ)
    simp only [inner_sub_left,inner_sub_right,inner_zero_left,add_zero]
    abel
  change ‖A-B‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_cirEnergyFluxForm_single_le _ _))
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_cirEnergyFluxForm_single_le _ _))
  exact (norm_add_le _ _).trans
    (add_le_add (norm_cirEnergyFluxForm_single_le _ _) (norm_cirEnergyFluxForm_single_le _ _))

end

end DufetelleMath.MathematicalFinance
