/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerForm
import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms
import DufetelleMath.MathematicalFinance.CIREnergyFormPerturbation

/-! Center-independent form norms for the stationary CIR Gårding inverse. -/

open InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirUniformFormGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirUniformFormGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirUniformFormGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      (cirClosedEnergyGraph ν rate μ →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _ inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (ξ j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)

/-- The selected local or full spatial form is bounded by the common
coefficient envelope and the normalized horizontal current budget. -/
theorem norm_cirSelectedSpatialForm_uniform_le (complete : Bool) (b : B × B × B) (L σ q : B)
    {M K : ℝ} (hP : ‖cirSelectedHorizontalFluxCoefficientMap hν hr j heavy complete‖ ≤ K)
    (hb : ‖b‖ ≤ M) (hL : ‖L‖ ≤ M) (hσ : ‖σ‖ ≤ M) (hq : ‖q‖ ≤ M) :
    let C := cirHardyMultiplierBudget ν rate false
    ‖if complete then cirLinearizedSpatialForm hν hr ξ j heavy b.1 b.2.1 b.2.2 L σ q
      else cirLocalSpatialForm hν hr ξ j heavy b.1 b.2.1 b.2.2 L σ q‖ ≤
      K*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M := by
  intro C
  let P := cirSelectedHorizontalFluxCoefficientMap hν hr j heavy complete
  let X := cirClosedEnergyGraph_component ν rate μe 1
  let Y := cirClosedEnergyGraph_component ν rate μe 2
  let S := cirClosedEnergyGraph_component ν rate μe 0
  let U := cirFluxTestScoreCoefficientMap hν hr j heavy false
  let W := cirFluxTestScoreCoefficientMap hν hr j heavy true
  let X' := X+U L
  let Y' := Y+W σ
  let G := (ξ^2/2) • Y
  let R := (lpTopMultiplier μe 2 q).comp S
  let a := cirEnergyFluxForm (P b) 0 X' 0
  let v := cirEnergyFluxForm G 0 Y' 0
  let c := cirEnergyFluxForm R 0 S 0
  have hx : X' = cirEnergyFluxTestCoordinate hν hr j heavy false (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L) :=
    (cirFluxTestScoreCoefficientMap_apply hν hr j heavy false L).symm
  have hy : Y' = cirEnergyFluxTestCoordinate hν hr j heavy true (Lp.aestronglyMeasurable σ) (ae_norm_le_Lp_top σ) :=
    (cirFluxTestScoreCoefficientMap_apply hν hr j heavy true σ).symm
  have hr₀ : R = (boundedRealLpMultiplier (Lp.aestronglyMeasurable q) (ae_norm_le_Lp_top q)).comp S := by
    change (lpTopMultiplier μe 2 q).comp S = _
    rw [lpTopMultiplier_apply]
  have he₀ : (if complete then cirLinearizedSpatialForm hν hr ξ j heavy b.1 b.2.1 b.2.2 L σ q
      else cirLocalSpatialForm hν hr ξ j heavy b.1 b.2.1 b.2.2 L σ q) =
        cirEnergyFluxForm (P b) G X' Y'+cirEnergyFluxForm R 0 S 0 := by
    rw [hx,hy,hr₀]
    cases complete
    · have hP₀ : P b = cirLocalHorizontalFlux hν hr j heavy b.1 b.2.1 b.2.2 :=
        cirLocalHorizontalFluxCoefficientMap_apply hν hr j heavy b.1 b.2.1 b.2.2
      rw [hP₀]
      rfl
    · have hP₀ : P b = cirLinearizedHorizontalFlux hν hr j heavy b.1 b.2.1 b.2.2 :=
        cirLinearizedHorizontalFluxCoefficientMap_apply hν hr j heavy b.1 b.2.1 b.2.2
      rw [hP₀]
      rfl
  have he₁ : cirEnergyFluxForm (P b) G X' Y'+cirEnergyFluxForm R 0 S 0 = a+v+c := by
    ext u z : 2
    change (⟪P b u,X' z⟫_ℝ+⟪G u,Y' z⟫_ℝ+(⟪R u,S z⟫_ℝ+⟪(0 : H),0⟫_ℝ)) =
      (⟪P b u,X' z⟫_ℝ+⟪(0 : H),0⟫_ℝ)+(⟪G u,Y' z⟫_ℝ+⟪(0 : H),0⟫_ℝ)+
        (⟪R u,S z⟫_ℝ+⟪(0 : H),0⟫_ℝ)
    simp only [inner_zero_left,add_zero]
  have he := he₀.trans he₁
  have hK : 0 ≤ K := (norm_nonneg P).trans hP
  have hM : 0 ≤ M := (norm_nonneg b).trans hb
  have hF : ‖P b‖ ≤ K*M := (P.le_opNorm _).trans (mul_le_mul hP hb (norm_nonneg _) hK)
  have hX : ‖X‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 1
  have hY : ‖Y‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 2
  have hS : ‖S‖ ≤ 1 := norm_cirClosedEnergyGraph_component_op_le 0
  have hU : ‖U‖ ≤ Real.sqrt (rate/ν)*C := norm_cirFluxTestScoreCoefficientMap_uniform_le hν hr j heavy false
  have hW : ‖W‖ ≤ C := by
    change ‖cirFluxTestScoreCoefficientMap hν hr j heavy true‖ ≤ cirHardyMultiplierBudget ν rate false
    simpa only [ite_true,one_mul] using norm_cirFluxTestScoreCoefficientMap_uniform_le hν hr j heavy true
  have hX' : ‖X'‖ ≤ 1+Real.sqrt (rate/ν)*C*M :=
    (norm_add_le X (U L)).trans (add_le_add hX ((U.le_opNorm L).trans
      (mul_le_mul hU hL (norm_nonneg _) ((norm_nonneg U).trans hU))))
  have hY' : ‖Y'‖ ≤ 1+C*M :=
    (norm_add_le Y (W σ)).trans (add_le_add hY ((W.le_opNorm σ).trans
      (mul_le_mul hW hσ (norm_nonneg _) ((norm_nonneg W).trans hW))))
  have hG : ‖G‖ ≤ ξ^2/2 := by
    change ‖(ξ^2/2) • Y‖ ≤ ξ^2/2
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ξ^2/2)]
    exact (mul_le_mul_of_nonneg_left hY (by positivity)).trans_eq (mul_one _)
  have hR : ‖R‖ ≤ M := ((lpTopMultiplier μe 2 q).opNorm_comp_le S).trans
    ((mul_le_mul ((lpTopMultiplier_apply_norm_le (p := 2) q).trans hq) hS (norm_nonneg S) hM).trans_eq (mul_one _))
  rw [he]
  calc
    _ ≤ ‖a‖+‖v‖+‖c‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖P b‖*‖X'‖+‖G‖*‖Y'‖+‖R‖*‖S‖ := add_le_add
      (add_le_add (norm_cirEnergyFluxForm_single_le _ _) (norm_cirEnergyFluxForm_single_le _ _))
      (norm_cirEnergyFluxForm_single_le _ _)
    _ ≤ K*M*(1+Real.sqrt (rate/ν)*C*M)+(ξ^2/2)*(1+C*M)+M*1 := by gcongr
    _ = _ := by rw [mul_one]

end DufetelleMath.MathematicalFinance
