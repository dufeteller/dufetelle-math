/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformEnergyMapNorms
import DufetelleMath.MathematicalFinance.CIRFluxCoefficientMaps

/-! Price-center independent operator norms for normalized CIR flux maps. -/

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 185000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirUniformFluxGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirUniformFluxGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

/-- The factor part of the uniform Hardy multiplier bound. -/
noncomputable def cirHardyMultiplierBudget (ν rate : ℝ) (inverse : Bool) : ℝ :=
  Real.sqrt (if inverse then 2*rate/(ν-1)+4/(ν-1)^2 else 2*(ν+1)/rate+4/rate^2)

/-- The gamma moment part of the uniform rank-one lift bound. -/
noncomputable def cirRankOneLiftBudget (ν rate : ℝ) (inverse : Bool) : ℝ :=
  Real.sqrt (if inverse then ν/(ν-1)+ν/rate else 1+(ν+1)/rate)

/-- Local current budget from the price and factor jets and the two Hardy multipliers. -/
noncomputable def cirLocalFluxCoefficientBudget (ν rate : ℝ) : ℝ :=
  1/2+(Real.sqrt (rate/ν))⁻¹*(1+ν*cirHardyMultiplierBudget ν rate true+
    (rate/ν+rate)*cirHardyMultiplierBudget ν rate false)

/-- Rank-one current budget from the two gamma moments and the factor lifts. -/
noncomputable def cirRankOneFluxCoefficientBudget (ν rate : ℝ) : ℝ :=
  (1/2)*cirRankOneLiftBudget ν rate false+(ν/2)*cirRankOneLiftBudget ν rate true*Real.sqrt (1+1/ν)+
    (1+ν/2)*cirRankOneLiftBudget ν rate false*Real.sqrt (1+1/ν)

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)

private theorem norm_fluxWeightedMap_comp_le (b : B) (P : V →L[ℝ] H) :
    ‖(lpTopMultiplier μe 2 b).comp P‖ ≤ ‖b‖*‖P‖ :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (lpTopMultiplier_apply_norm_le b) (norm_nonneg _))

omit [IsLocallyFiniteMeasure μe] in
private theorem component_norm_le_triple (b : B × B × B) :
    ‖b.1‖ ≤ ‖b‖ ∧ ‖b.2.1‖ ≤ ‖b‖ ∧ ‖b.2.2‖ ≤ ‖b‖ := by
  exact ⟨le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- The local flux varies with its coefficient triple by a bound that is
independent of the price center and the chosen stationary weight. -/
theorem norm_cirLocalHorizontalFluxCoefficientMap_uniform_le :
    ‖cirLocalHorizontalFluxCoefficientMap hν hr j heavy‖ ≤ cirLocalFluxCoefficientBudget ν rate := by
  have hν₀ : 0 < ν := lt_trans zero_lt_one hν
  let r := (Real.sqrt (rate/ν))⁻¹
  let I := cirHardyMultiplierBudget ν rate true
  let S := cirHardyMultiplierBudget ν rate false
  have hr₀ : 0 ≤ r := by dsimp only [r]; positivity
  have hI₀ : 0 ≤ I := Real.sqrt_nonneg _
  have hS₀ : 0 ≤ S := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ 1/2+r*(1+ν*I+(rate/ν+rate)*S) by positivity) fun b => ?_
  obtain ⟨ha,hD,hc⟩ := component_norm_le_triple j heavy b
  let X := cirClosedEnergyGraph_component ν rate μe 1
  let Y := cirClosedEnergyGraph_component ν rate μe 2
  let Z := cirClosedEnergyGraph_hardyMul hν hr j heavy true
  let W := cirClosedEnergyGraph_hardyMul hν hr j heavy false
  let M := lpTopMultiplier μe 2
  let A := (M ((1/2 : ℝ) • b.1)).comp X
  let B₀ := (M b.2.2).comp Y
  let C := (M (ν • b.2.2)).comp Z
  let D := (M ((rate/ν) • b.2.1-rate • b.2.2)).comp W
  change ‖A+r • B₀+r • (C+D)‖ ≤ _
  have hA : ‖A‖ ≤ (1/2)*‖b‖ := by
    refine (norm_fluxWeightedMap_comp_le j heavy _ X).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    calc
      _ ≤ ((1/2)*‖b.1‖)*1 := mul_le_mul_of_nonneg_left
        (norm_cirClosedEnergyGraph_component_op_le 1) (by positivity)
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left ha (by norm_num)
  have hB : ‖B₀‖ ≤ ‖b‖ := by
    refine (norm_fluxWeightedMap_comp_le j heavy _ Y).trans ?_
    exact (mul_le_mul_of_nonneg_left (norm_cirClosedEnergyGraph_component_op_le 2) (norm_nonneg _)).trans
      (by rwa [mul_one])
  have hC : ‖C‖ ≤ (ν*‖b‖)*I := by
    refine (norm_fluxWeightedMap_comp_le j heavy _ Z).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hν₀]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc hν₀.le)
      (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy true) (norm_nonneg _) (by positivity)
  have hD₀ : ‖D‖ ≤ ((rate/ν+rate)*‖b‖)*S := by
    refine (norm_fluxWeightedMap_comp_le j heavy _ W).trans ?_
    apply mul_le_mul _ (norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy false)
      (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (div_pos hr hν₀),abs_of_pos hr,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hD (div_nonneg hr.le hν₀.le)) (mul_le_mul_of_nonneg_left hc hr.le)
  have hSum := (norm_add_le (A+r • B₀) (r • (C+D))).trans
    (add_le_add (norm_add_le A (r • B₀)) (le_refl _))
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr₀] at hSum
  refine hSum.trans ((add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hB hr₀))
    (mul_le_mul_of_nonneg_left ((norm_add_le C D).trans (add_le_add hC hD₀)) hr₀)).trans_eq ?_)
  change _ = (1/2+r*(1+ν*I+(rate/ν+rate)*S))*‖b‖
  ring

/-- The full rank-one correction has a price-center independent bound at
both stationary factor weights. -/
theorem norm_cirRankOneFluxCoefficientMap_uniform_le :
    ‖cirRankOneFluxCoefficientMap hν hr j heavy‖ ≤ cirRankOneFluxCoefficientBudget ν rate := by
  have hν₀ : 0 < ν := lt_trans zero_lt_one hν
  let W₀ := cirRankOneLiftBudget ν rate false
  let I₀ := cirRankOneLiftBudget ν rate true
  let K₀ := Real.sqrt (1+1/ν)
  have hW₀ : 0 ≤ W₀ := Real.sqrt_nonneg _
  have hI₀ : 0 ≤ I₀ := Real.sqrt_nonneg _
  have hK₀ : 0 ≤ K₀ := Real.sqrt_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _
    (show 0 ≤ (1/2)*W₀+(ν/2)*I₀*K₀+(1+ν/2)*W₀*K₀ by positivity) fun b => ?_
  obtain ⟨ha,hD,hc⟩ := component_norm_le_triple j heavy b
  let k := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).1 0
  let kₓ := cirClosedEnergyFactorMoment hν hr j heavy (cirGammaFactorMoment_memLp hν hr).2 1
  let W := cirRankOneFactorLift hν hr j heavy false
  let I := cirRankOneFactorLift hν hr j heavy true
  let M := lpTopMultiplier μe 2
  let A := (M ((1/2 : ℝ) • b.1)).comp (W.comp kₓ)
  let C := (M ((ν/2) • b.2.2)).comp (I.comp k)
  let D := (M (b.2.1-(ν/2) • b.2.2)).comp (W.comp k)
  change ‖A+C+D‖ ≤ _
  obtain ⟨hk,hkₓ⟩ := norm_cirClosedEnergyNormalizedMoments_op_le hν hr j heavy
  have hW : ‖W‖ ≤ W₀ := norm_cirRankOneFactorLift_uniform_le hν hr j heavy false
  have hI : ‖I‖ ≤ I₀ := norm_cirRankOneFactorLift_uniform_le hν hr j heavy true
  have hWx : ‖W.comp kₓ‖ ≤ W₀ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa only [mul_one] using mul_le_mul hW hkₓ (norm_nonneg _) hW₀)
  have hIk : ‖I.comp k‖ ≤ I₀*K₀ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hI hk (norm_nonneg _) hI₀)
  have hWk : ‖W.comp k‖ ≤ W₀*K₀ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hW hk (norm_nonneg _) hW₀)
  have hA : ‖A‖ ≤ ((1/2)*‖b‖)*W₀ := by
    refine (norm_fluxWeightedMap_comp_le j heavy _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num)) hWx (norm_nonneg _) (by positivity)
  have hC : ‖C‖ ≤ ((ν/2)*‖b‖)*(I₀*K₀) := by
    refine (norm_fluxWeightedMap_comp_le j heavy _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ν/2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) hIk (norm_nonneg _) (by positivity)
  have hD₀ : ‖D‖ ≤ ((1+ν/2)*‖b‖)*(W₀*K₀) := by
    refine (norm_fluxWeightedMap_comp_le j heavy _ _).trans ?_
    apply mul_le_mul _ hWk (norm_nonneg _) (by positivity)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ν/2),add_mul,one_mul]
    exact add_le_add hD (mul_le_mul_of_nonneg_left hc (by positivity))
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hA hC) hD₀).trans_eq ?_)
  change _ = ((1/2)*W₀+(ν/2)*I₀*K₀+(1+ν/2)*W₀*K₀)*‖b‖
  ring

/-- The local and rank-one current budgets control the true linearized
horizontal current at every price center. -/
theorem norm_cirLinearizedHorizontalFluxCoefficientMap_uniform_le :
    ‖cirLinearizedHorizontalFluxCoefficientMap hν hr j heavy‖ ≤
      cirLocalFluxCoefficientBudget ν rate+cirRankOneFluxCoefficientBudget ν rate := by
  rw [cirLinearizedHorizontalFluxCoefficientMap]
  exact (norm_sub_le (cirLocalHorizontalFluxCoefficientMap hν hr j heavy)
    (cirRankOneFluxCoefficientMap hν hr j heavy)).trans
      (add_le_add (norm_cirLocalHorizontalFluxCoefficientMap_uniform_le hν hr j heavy)
        (norm_cirRankOneFluxCoefficientMap_uniform_le hν hr j heavy))

/-- The horizontal and vertical score maps share the uniform Hardy bound. -/
theorem norm_cirFluxTestScoreCoefficientMap_uniform_le (vertical : Bool) :
    ‖cirFluxTestScoreCoefficientMap hν hr j heavy vertical‖ ≤
      (if vertical then 1 else Real.sqrt (rate/ν))*cirHardyMultiplierBudget ν rate false := by
  let M := lpTopMultiplier μe 2
  let P := cirClosedEnergyGraph_hardyMul hν hr j heavy false
  let s := if vertical then 1 else Real.sqrt (rate/ν)
  have hs : 0 ≤ s := by cases vertical <;> simp [s,Real.sqrt_nonneg]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hs (Real.sqrt_nonneg _)) fun b => ?_
  change ‖s • (M b).comp P‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  have hP : ‖P‖ ≤ cirHardyMultiplierBudget ν rate false :=
    norm_cirClosedEnergyGraph_hardyMul_uniform_le hν hr j heavy false
  have hB := (norm_fluxWeightedMap_comp_le j heavy b P).trans (mul_le_mul_of_nonneg_left hP (norm_nonneg b))
  refine (mul_le_mul_of_nonneg_left hB hs).trans_eq ?_
  change s*(‖b‖*cirHardyMultiplierBudget ν rate false) = s*cirHardyMultiplierBudget ν rate false*‖b‖
  ring

end

end DufetelleMath.MathematicalFinance
