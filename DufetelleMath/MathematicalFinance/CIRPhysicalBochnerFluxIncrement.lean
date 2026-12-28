/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRBochnerFluxSourceDifference
import DufetelleMath.MathematicalFinance.CIRCoefficientShiftLinearity

/-! A first-order translation estimate for the physical time-dependent flux source. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirPhysicalBochnerGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirPhysicalBochnerGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

noncomputable local instance cirPhysicalBochnerSourceGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup
      ((Lp ℝ 2 μ × Lp ℝ 2 μ) →L[ℝ] cirClosedEnergyGraph ν rate μ →L[ℝ] ℝ) :=
  @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ _ _
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (RingHom.id ℝ) inferInstance

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μe : Type)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)

private theorem aeStronglyMeasurable_cirPhysicalFluxPairSource
    (L σ : ℝ → B) (hL : Continuous L) (hσ : Continuous σ) :
    AEStronglyMeasurable (fun t => cirPhysicalFluxPairSource hν hr j heavy (L t) (σ t)) τ := by
  let _ : SecondCountableTopologyEither ℝ ((H × H) →L[ℝ] V →L[ℝ] ℝ) :=
    secondCountableTopologyEither_of_left ℝ _
  exact (continuous_cirPhysicalFluxPairSource hν hr j heavy L σ hL hσ).aestronglyMeasurable

/-- A uniform norm bound for the flux load map on a bounded set of scores. -/
noncomputable def cirPhysicalFluxPairSourceBound (M : ℝ≥0) : ℝ≥0 :=
  ‖cirClosedEnergyGraph_component ν rate μe 1‖₊+‖cirFluxTestScoreCoefficientMap hν hr j heavy false‖₊*M+
    (‖cirClosedEnergyGraph_component ν rate μe 2‖₊+‖cirFluxTestScoreCoefficientMap hν hr j heavy true‖₊*M)

private theorem norm_cirPhysicalFluxPairSource_le_bound (L σ : B) (M : ℝ≥0)
    (hL : ‖L‖ ≤ M) (hσ : ‖σ‖ ≤ M) :
    ‖cirPhysicalFluxPairSource hν hr j heavy L σ‖ ≤ cirPhysicalFluxPairSourceBound hν hr j heavy M := by
  refine (norm_cirPhysicalFluxPairSource_le hν hr j heavy L σ).trans ?_
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hL (norm_nonneg (cirFluxTestScoreCoefficientMap hν hr j heavy false))))
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hσ (norm_nonneg (cirFluxTestScoreCoefficientMap hν hr j heavy true))))

/-- The continuous physical score paths induce the flux load on
time-square-integrable normalized flux pairs. -/
noncomputable def cirBochnerPhysicalFluxSource
    (L σ : ℝ → B) (hL : Continuous L) (hσ : Continuous σ) (M : ℝ≥0)
    (hM : ∀ᵐ t ∂τ, ‖L t‖ ≤ M ∧ ‖σ t‖ ≤ M) : Lp (H × H) 2 τ →L[ℝ] Lp (V →L[ℝ] ℝ) 2 τ :=
  lpOperatorFamily (fun t => cirPhysicalFluxPairSource hν hr j heavy (L t) (σ t))
    (aeStronglyMeasurable_cirPhysicalFluxPairSource hν hr j heavy L σ hL hσ)
    (cirPhysicalFluxPairSourceBound hν hr j heavy M)
    (hM.mono fun t ht => norm_cirPhysicalFluxPairSource_le_bound hν hr j heavy (L t) (σ t) M ht.1 ht.2)

/-- If the scores have first-order price increments, the dual source
difference has the same bound as the flux-pair increment plus the explicit
score variation acting on the original flux-pair data. -/
theorem norm_cirBochnerPhysicalFluxSource_priceShift_sub_le
    (L σ : ℝ → B) (hL : Continuous L) (hσ : Continuous σ) (M Λ : ℝ≥0)
    (hM : ∀ᵐ t ∂τ, ‖L t‖ ≤ M ∧ ‖σ t‖ ≤ M)
    (f : Lp (H × H) 2 τ) (h : ℝ) (hh : |h| ≤ 1)
    (hInc : ∀ᵐ t ∂τ,
      let P := cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j h heavy
      ‖P (L t)-L t‖ ≤ Λ * |h| ∧ ‖P (σ t)-σ t‖ ≤ Λ * |h|) :
    let F := cirBochnerPhysicalFluxSource hν hr j heavy L σ hL hσ M hM f
    let C₁ := cirPhysicalFluxPairSourceBound hν hr j heavy (M+1)
    let C₂ := ‖cirFluxTestScoreCoefficientMap hν hr j heavy false‖*((Λ : ℝ)+1)+
      ‖cirFluxTestScoreCoefficientMap hν hr j heavy true‖*Λ
    ‖(cirClosedEnergyGraph_priceShiftDual hν hr j h heavy).compLpL 2 τ F-F‖ ≤
      (C₁ : ℝ)*‖(cirPriceShiftFluxPair hν hr j h heavy).compLpL 2 τ f-f‖+C₂ * |h| * ‖f‖ := by
  intro F C₁ C₂
  let P := cirPriceShiftCoefficient (lt_trans zero_lt_one hν) hr j h heavy
  let L' (t : ℝ) := cirPriceShiftTestScore hν hr j h heavy false (L t)
  let σ' (t : ℝ) := cirPriceShiftTestScore hν hr j h heavy true (σ t)
  let c := cirPriceShiftScoreCorrection ν rate j h heavy
  have hc : ‖c‖ ≤ |h| := norm_cirPriceShiftScoreCorrection_le j h heavy
  have hL' : Continuous L' := (continuous_cirPriceShiftTestScore hν hr j h heavy false).comp hL
  have hσ' : Continuous σ' := (continuous_cirPriceShiftTestScore hν hr j h heavy true).comp hσ
  have hM' : ∀ᵐ t ∂τ, ‖L' t‖ ≤ (M+1 : ℝ≥0) ∧ ‖σ' t‖ ≤ (M+1 : ℝ≥0) := by
    filter_upwards [hM] with t ht
    have hP := norm_cirPriceShiftCoefficient_le (lt_trans zero_lt_one hν) hr j h heavy
    constructor
    · change ‖P (L t)+c‖ ≤ (M : ℝ)+1
      exact (norm_add_le _ _).trans (add_le_add ((hP (L t)).trans ht.1) (hc.trans hh))
    · change ‖P (σ t)+0‖ ≤ (M : ℝ)+1
      rw [add_zero]
      exact ((hP (σ t)).trans ht.2).trans (by linarith)
  let K : ℝ≥0 := ⟨C₂ * |h|,by dsimp only [C₂]; positivity⟩
  have hK : ∀ᵐ t ∂τ, ‖cirFluxTestScoreCoefficientMap hν hr j heavy false‖*‖L' t-L t‖+
      ‖cirFluxTestScoreCoefficientMap hν hr j heavy true‖*‖σ' t-σ t‖ ≤ K := by
    filter_upwards [hInc] with t ht
    have h₀ : ‖L' t-L t‖ ≤ ((Λ : ℝ)+1) * |h| := by
      change ‖P (L t)+c-L t‖ ≤ _
      rw [add_sub_right_comm,add_mul,one_mul]
      exact (norm_add_le _ _).trans (add_le_add ht.1 hc)
    have h₁ : ‖σ' t-σ t‖ ≤ Λ * |h| := by
      change ‖P (σ t)+0-σ t‖ ≤ _
      simpa only [add_zero] using ht.2
    refine (add_le_add (mul_le_mul_of_nonneg_left h₀ (norm_nonneg (cirFluxTestScoreCoefficientMap hν hr j heavy false)))
      (mul_le_mul_of_nonneg_left h₁ (norm_nonneg (cirFluxTestScoreCoefficientMap hν hr j heavy true)))).trans_eq ?_
    change _ = C₂ * |h|
    dsimp only [C₂]
    ring
  exact norm_cirBochnerFluxSource_priceShift_sub_le hν hr j h heavy L σ
    (aeStronglyMeasurable_cirPhysicalFluxPairSource hν hr j heavy L σ hL hσ)
    (aeStronglyMeasurable_cirPhysicalFluxPairSource hν hr j heavy L' σ' hL' hσ')
    (cirPhysicalFluxPairSourceBound hν hr j heavy M) C₁ K
    (hM.mono fun t ht => norm_cirPhysicalFluxPairSource_le_bound hν hr j heavy (L t) (σ t) M ht.1 ht.2)
    (hM'.mono fun t ht => norm_cirPhysicalFluxPairSource_le_bound hν hr j heavy (L' t) (σ' t) (M+1) ht.1 ht.2)
    hK f

end

end DufetelleMath.MathematicalFinance
