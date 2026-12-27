/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceAdjointCoordinates
import DufetelleMath.MathematicalFinance.CIRFluxCoefficientMaps
import DufetelleMath.MathematicalFinance.CIRFluxSourceTransfer

/-! Translation and coefficient estimates for the physical CIR flux load. -/

open Filter InnerProductSpace MeasureTheory
open scoped ENNReal RealInnerProductSpace

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

noncomputable local instance cirPriceSourceGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPriceSourceGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)

private noncomputable def cirFluxPairSourceMap (X Y : V →L[ℝ] H) : (H × H) →L[ℝ] V →L[ℝ] ℝ :=
  let P := (ContinuousLinearMap.compL ℝ V H ℝ).flip
  ((P X).comp (innerSL ℝ)).comp (ContinuousLinearMap.fst ℝ H H)+
    ((P Y).comp (innerSL ℝ)).comp (ContinuousLinearMap.snd ℝ H H)

private theorem cirFluxPairSourceMap_norm_le (X Y : V →L[ℝ] H) :
    ‖cirFluxPairSourceMap j heavy X Y‖ ≤ ‖X‖+‖Y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖cirEnergyFluxFunctional f.1 f.2 X Y‖ ≤ _
  calc
    _ ≤ ‖f.1‖*‖X‖+‖f.2‖*‖Y‖ := cirEnergyFluxFunctional_norm_le f.1 f.2 X Y
    _ ≤ ‖f‖*‖X‖+‖f‖*‖Y‖ := add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = _ := by ring

/-- The physical flux-pair load is a bounded linear map to the graph dual
at either energy weight. -/
noncomputable def cirPhysicalFluxPairSource (L σ : B) : (H × H) →L[ℝ] V →L[ℝ] ℝ :=
  cirFluxPairSourceMap j heavy
    (cirEnergyFluxTestCoordinate hν hr j heavy false (Lp.aestronglyMeasurable L) (ae_norm_le_Lp_top L))
    (cirEnergyFluxTestCoordinate hν hr j heavy true (Lp.aestronglyMeasurable σ) (ae_norm_le_Lp_top σ))

/-- The norm of the physical load is bounded uniformly on bounded score sets. -/
theorem norm_cirPhysicalFluxPairSource_le (L σ : B) :
    ‖cirPhysicalFluxPairSource hν hr j heavy L σ‖ ≤
      ‖cirClosedEnergyGraph_component ν rate μ 1‖+‖cirFluxTestScoreCoefficientMap hν hr j heavy false‖*‖L‖+
      (‖cirClosedEnergyGraph_component ν rate μ 2‖+‖cirFluxTestScoreCoefficientMap hν hr j heavy true‖*‖σ‖) := by
  let X := cirFluxTestScoreCoefficientMap hν hr j heavy false
  let Y := cirFluxTestScoreCoefficientMap hν hr j heavy true
  let X₀ := cirClosedEnergyGraph_component ν rate μ 1
  let Y₀ := cirClosedEnergyGraph_component ν rate μ 2
  change ‖cirFluxPairSourceMap j heavy (X₀+X L) (Y₀+Y σ)‖ ≤ _
  exact (cirFluxPairSourceMap_norm_le j heavy _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl (X.le_opNorm _)))
    ((norm_add_le _ _).trans (add_le_add le_rfl (Y.le_opNorm _))))

/-- Continuous coefficient paths give a continuous path of flux load operators. -/
theorem continuous_cirPhysicalFluxPairSource {Z : Type*} [TopologicalSpace Z]
    (L σ : Z → B) (hL : Continuous L) (hσ : Continuous σ) :
    Continuous (fun t => cirPhysicalFluxPairSource hν hr j heavy (L t) (σ t)) := by
  let U := cirFluxTestScoreCoefficientMap hν hr j heavy false
  let Z₀ := cirFluxTestScoreCoefficientMap hν hr j heavy true
  let X (t : Z) := cirClosedEnergyGraph_component ν rate μ 1+U (L t)
  let Y (t : Z) := cirClosedEnergyGraph_component ν rate μ 2+Z₀ (σ t)
  let P := (ContinuousLinearMap.compL ℝ V H ℝ).flip
  let I : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  have hX : Continuous X := continuous_const.add (U.continuous.comp hL)
  have hY : Continuous Y := continuous_const.add (Z₀.continuous.comp hσ)
  change Continuous (fun t => ((P (X t)).comp I).comp (ContinuousLinearMap.fst ℝ H H)+
    ((P (Y t)).comp I).comp (ContinuousLinearMap.snd ℝ H H))
  exact (((P.continuous.comp hX).clm_comp continuous_const).clm_comp continuous_const).add
    (((P.continuous.comp hY).clm_comp continuous_const).clm_comp continuous_const)

/-- The load map varies linearly with the two normalization scores. -/
theorem norm_cirPhysicalFluxPairSource_sub_le (L L' σ σ' : B) :
    ‖cirPhysicalFluxPairSource hν hr j heavy L' σ'-cirPhysicalFluxPairSource hν hr j heavy L σ‖ ≤
      ‖cirFluxTestScoreCoefficientMap hν hr j heavy false‖*‖L'-L‖+
        ‖cirFluxTestScoreCoefficientMap hν hr j heavy true‖*‖σ'-σ‖ := by
  let X := cirFluxTestScoreCoefficientMap hν hr j heavy false
  let Y := cirFluxTestScoreCoefficientMap hν hr j heavy true
  have he : cirPhysicalFluxPairSource hν hr j heavy L' σ'-cirPhysicalFluxPairSource hν hr j heavy L σ =
      cirFluxPairSourceMap j heavy (X (L'-L)) (Y (σ'-σ)) := by
    apply ContinuousLinearMap.ext
    intro f
    apply ContinuousLinearMap.ext
    intro v
    let X₀ := cirClosedEnergyGraph_component ν rate μ 1
    let Y₀ := cirClosedEnergyGraph_component ν rate μ 2
    change (⟪f.1,(X₀+X L') v⟫_ℝ+⟪f.2,(Y₀+Y σ') v⟫_ℝ)-
      (⟪f.1,(X₀+X L) v⟫_ℝ+⟪f.2,(Y₀+Y σ) v⟫_ℝ) =
        ⟪f.1,X (L'-L) v⟫_ℝ+⟪f.2,Y (σ'-σ) v⟫_ℝ
    simp only [map_sub,sub_apply,add_apply,inner_add_right,inner_sub_right]
    abel
  rw [he]
  exact (cirFluxPairSourceMap_norm_le j heavy _ _).trans (add_le_add (X.le_opNorm _) (Y.le_opNorm _))

/-- The translated flux load is obtained by translating the normalized
currents and the test scores of the physical flux pair. -/
theorem cirPhysicalFluxPairSource_priceShift (h : ℝ) (L σ : B) (f : H × H) :
    let P := cirPriceShiftLp (lt_trans zero_lt_one hν) hr j h heavy
    let Q := cirClosedEnergyGraph_priceShiftDual hν hr j h heavy
    let L' := cirPriceShiftTestScore hν hr j h heavy false L
    let σ' := cirPriceShiftTestScore hν hr j h heavy true σ
    Q (cirPhysicalFluxPairSource hν hr j heavy L σ f) =
      cirPhysicalFluxPairSource hν hr j heavy L' σ' (P f.1,P f.2) := by
  intro P Q L' σ'
  let W := cirClosedEnergyGraph_priceShiftAdjoint hν hr j h heavy
  let X (b : B) := cirEnergyFluxTestCoordinate hν hr j heavy false (Lp.aestronglyMeasurable b) (ae_norm_le_Lp_top b)
  let Y (b : B) := cirEnergyFluxTestCoordinate hν hr j heavy true (Lp.aestronglyMeasurable b) (ae_norm_le_Lp_top b)
  ext v
  change ⟪f.1,X L (W v)⟫_ℝ+⟪f.2,Y σ (W v)⟫_ℝ = ⟪P f.1,X L' v⟫_ℝ+⟪P f.2,Y σ' v⟫_ℝ
  have hPair (F G G' : H)
      (hG : G =ᵐ[μ] fun z => cirPriceShiftWeight j h z.1*G' (z.1-h,z.2)) :
      ⟪F,G⟫_ℝ = ⟪P F,G'⟫_ℝ := by
    rw [L2.inner_def,L2.inner_def]
    simp only [Real.inner_apply]
    rw [cirPriceShiftLp_weighted_pairing (lt_trans zero_lt_one hν) hr j h heavy F G']
    apply integral_congr_ae
    filter_upwards [hG] with z hz
    rw [hz]
  exact congrArg₂ (·+·)
    (hPair f.1 _ _ (cirEnergyFluxTestCoordinate_priceShiftAdjoint_ae hν hr j h heavy false L v))
    (hPair f.2 _ _ (cirEnergyFluxTestCoordinate_priceShiftAdjoint_ae hν hr j h heavy true σ v))

end

end DufetelleMath.MathematicalFinance
