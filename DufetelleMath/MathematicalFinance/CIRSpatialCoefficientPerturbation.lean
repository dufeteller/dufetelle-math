/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFluxCoefficientMaps
import DufetelleMath.MathematicalFinance.CIREnergyFormPerturbation

/-! Quantitative stability of the physical CIR forms under bounded coefficient changes. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirCoefficientPerturbGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirCoefficientPerturbGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirCoefficientPerturbFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)
local notation "S" => cirClosedEnergyGraph_component ν rate μ 0

/-- A Lipschitz constant for the spatial form on bounded coefficient
sets for a given normalized horizontal current map. -/
noncomputable def cirSpatialCoefficientPerturbationConstant (P : (B × B × B) →L[ℝ] V →L[ℝ] H)
    (M : ℝ) : ℝ :=
  let X := cirClosedEnergyGraph_component ν rate μ 1
  let G := (ξ^2/2) • cirClosedEnergyGraph_component ν rate μ 2
  let L := cirFluxTestScoreCoefficientMap hν hr j heavy false
  let Y := cirFluxTestScoreCoefficientMap hν hr j heavy true
  ‖P‖*(‖X‖+‖L‖*M)+‖P‖*M*‖L‖+‖G‖*‖Y‖+‖S‖*‖S‖

theorem cirSpatialCoefficientPerturbationConstant_nonneg
    (P : (B × B × B) →L[ℝ] V →L[ℝ] H) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy P M := by
  unfold cirSpatialCoefficientPerturbationConstant
  positivity

private noncomputable def cirVariationalCoefficientForm
    (F : V →L[ℝ] H) (L σ q : B) : V →L[ℝ] V →L[ℝ] ℝ :=
  cirEnergyFluxForm F ((ξ^2/2) • cirClosedEnergyGraph_component ν rate μ 2)
    (cirEnergyFluxTestCoordinate hν hr j heavy false (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L))
    (cirEnergyFluxTestCoordinate hν hr j heavy true (Lp.aestronglyMeasurable σ) (ae_norm_le_Lp_top σ))+
    cirEnergyFluxForm ((lpTopMultiplier μ 2 q).comp S) 0 S 0

private theorem norm_cirVariationalCoefficientForm_sub_le
    (P : (B × B × B) →L[ℝ] V →L[ℝ] H) (b₀ b₁ : B × B × B) (L₀ L₁ σ₀ σ₁ q₀ q₁ : B)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hb : ‖b₀‖ ≤ M) (hL : ‖L₁‖ ≤ M)
    (hbδ : ‖b₁-b₀‖ ≤ δ) (hLδ : ‖L₁-L₀‖ ≤ δ) (hσδ : ‖σ₁-σ₀‖ ≤ δ) (hqδ : ‖q₁-q₀‖ ≤ δ) :
    ‖cirVariationalCoefficientForm hν hr ξ j heavy (P b₁) L₁ σ₁ q₁-
      cirVariationalCoefficientForm hν hr ξ j heavy (P b₀) L₀ σ₀ q₀‖ ≤
        cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy P M*δ := by
  let F₀ := P b₀
  let F₁ := P b₁
  let G := (ξ^2/2) • cirClosedEnergyGraph_component ν rate μ 2
  let L := cirFluxTestScoreCoefficientMap hν hr j heavy false
  let Y := cirFluxTestScoreCoefficientMap hν hr j heavy true
  let Xbase := cirClosedEnergyGraph_component ν rate μ 1
  let Ybase := cirClosedEnergyGraph_component ν rate μ 2
  let X₀ := Xbase+L L₀
  let X₁ := Xbase+L L₁
  let Y₀ := Ybase+Y σ₀
  let Y₁ := Ybase+Y σ₁
  let Mq := lpTopMultiplier μ 2
  let Q₀ := (Mq q₀).comp S
  let Q₁ := (Mq q₁).comp S
  have hF₀ : ‖F₀‖ ≤ ‖P‖*M :=
    (P.le_opNorm b₀).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  have hF : ‖F₁-F₀‖ ≤ ‖P‖*δ := by
    change ‖P b₁-P b₀‖ ≤ _
    rw [← map_sub]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbδ (norm_nonneg _))
  have hX₁ : ‖X₁‖ ≤ ‖Xbase‖+‖L‖*M := (norm_add_le _ _).trans
    (add_le_add le_rfl ((L.le_opNorm L₁).trans (mul_le_mul_of_nonneg_left hL (norm_nonneg _))))
  have hX : ‖X₁-X₀‖ ≤ ‖L‖*δ := by
    change ‖(Xbase+L L₁)-(Xbase+L L₀)‖ ≤ _
    rw [add_sub_add_left_eq_sub,← map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hLδ (norm_nonneg _))
  have hY : ‖Y₁-Y₀‖ ≤ ‖Y‖*δ := by
    change ‖(Ybase+Y σ₁)-(Ybase+Y σ₀)‖ ≤ _
    rw [add_sub_add_left_eq_sub,← map_sub]
    exact (Y.le_opNorm _).trans (mul_le_mul_of_nonneg_left hσδ (norm_nonneg _))
  have hQ : ‖Q₁-Q₀‖ ≤ δ*‖S‖ := by
    change ‖(Mq q₁).comp S-(Mq q₀).comp S‖ ≤ _
    rw [← ContinuousLinearMap.sub_comp,← map_sub]
    exact ((Mq (q₁-q₀)).opNorm_comp_le S).trans
      (mul_le_mul_of_nonneg_right ((lpTopMultiplier_apply_norm_le (p := 2) (q₁-q₀)).trans hqδ) (norm_nonneg _))
  change ‖(cirEnergyFluxForm F₁ G X₁ Y₁+cirEnergyFluxForm Q₁ 0 S 0)-
    (cirEnergyFluxForm F₀ G X₀ Y₀+cirEnergyFluxForm Q₀ 0 S 0)‖ ≤ _
  calc
    _ ≤ ‖F₁-F₀‖*‖X₁‖+‖F₀‖*‖X₁-X₀‖+‖G‖*‖Y₁-Y₀‖+‖Q₁-Q₀‖*‖S‖ :=
      norm_cirEnergyFluxReactionForm_sub_le F₀ F₁ G X₀ X₁ Y₀ Y₁ Q₀ Q₁ S
    _ ≤ (‖P‖*δ)*(‖Xbase‖+‖L‖*M)+(‖P‖*M)*(‖L‖*δ)+‖G‖*(‖Y‖*δ)+(δ*‖S‖)*‖S‖ := by
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul hF hX₁ (norm_nonneg _) (by positivity))
        (mul_le_mul hF₀ hX (norm_nonneg _) (by positivity)))
        (mul_le_mul_of_nonneg_left hY (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
    _ = _ := by
      change _ = (‖P‖*(‖Xbase‖+‖L‖*M)+‖P‖*M*‖L‖+‖G‖*‖Y‖+‖S‖*‖S‖)*δ
      ring

/-- Quantitative coefficient stability of the local physical form. -/
theorem norm_cirLocalSpatialForm_sub_le (b₀ b₁ : B × B × B) (L₀ L₁ σ₀ σ₁ q₀ q₁ : B)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hb : ‖b₀‖ ≤ M) (hL : ‖L₁‖ ≤ M)
    (hbδ : ‖b₁-b₀‖ ≤ δ) (hLδ : ‖L₁-L₀‖ ≤ δ) (hσδ : ‖σ₁-σ₀‖ ≤ δ) (hqδ : ‖q₁-q₀‖ ≤ δ) :
    ‖cirLocalSpatialForm hν hr ξ j heavy b₁.1 b₁.2.1 b₁.2.2 L₁ σ₁ q₁-
      cirLocalSpatialForm hν hr ξ j heavy b₀.1 b₀.2.1 b₀.2.2 L₀ σ₀ q₀‖ ≤
        cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy
          (cirLocalHorizontalFluxCoefficientMap hν hr j heavy) M*δ :=
  norm_cirVariationalCoefficientForm_sub_le hν hr ξ j heavy (cirLocalHorizontalFluxCoefficientMap hν hr j heavy)
    b₀ b₁ L₀ L₁ σ₀ σ₁ q₀ q₁ hM hδ hb hL hbδ hLδ hσδ hqδ

/-- Quantitative coefficient stability of the form with the full gamma rank-one correction. -/
theorem norm_cirLinearizedSpatialForm_sub_le (b₀ b₁ : B × B × B) (L₀ L₁ σ₀ σ₁ q₀ q₁ : B)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hb : ‖b₀‖ ≤ M) (hL : ‖L₁‖ ≤ M)
    (hbδ : ‖b₁-b₀‖ ≤ δ) (hLδ : ‖L₁-L₀‖ ≤ δ) (hσδ : ‖σ₁-σ₀‖ ≤ δ) (hqδ : ‖q₁-q₀‖ ≤ δ) :
    ‖cirLinearizedSpatialForm hν hr ξ j heavy b₁.1 b₁.2.1 b₁.2.2 L₁ σ₁ q₁-
      cirLinearizedSpatialForm hν hr ξ j heavy b₀.1 b₀.2.1 b₀.2.2 L₀ σ₀ q₀‖ ≤
        cirSpatialCoefficientPerturbationConstant hν hr ξ j heavy
          (cirLinearizedHorizontalFluxCoefficientMap hν hr j heavy) M*δ :=
  norm_cirVariationalCoefficientForm_sub_le hν hr ξ j heavy (cirLinearizedHorizontalFluxCoefficientMap hν hr j heavy)
    b₀ b₁ L₀ L₁ σ₀ σ₁ q₀ q₁ hM hδ hb hL hbδ hLδ hσδ hqδ

end

end DufetelleMath.MathematicalFinance
