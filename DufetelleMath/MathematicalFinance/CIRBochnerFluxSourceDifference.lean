/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRFluxSourcePriceShift
import Foundations.Analysis.LpOperatorFamilyTranspose

/-! Physical price increments of a time-dependent normalized CIR flux load. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirBochnerFluxGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirBochnerFluxGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

section

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μ" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "V" => (cirClosedEnergyGraph ν rate μ : Type)
local notation "H" => (Lp ℝ 2 μ : Type)
local notation "B" => (Lp ℝ ⊤ μ : Type)

/-- Translating both currents of a normalized flux data pair. -/
noncomputable def cirPriceShiftFluxPair : (H × H) →L[ℝ] (H × H) :=
  let P := cirPriceShiftLp (E := ℝ) (lt_trans zero_lt_one hν) hr j h heavy
  (P.comp (ContinuousLinearMap.fst ℝ H H)).prod (P.comp (ContinuousLinearMap.snd ℝ H H))

/-- The Bochner dual-source difference is bounded by the difference of
the normalized flux pair and the change of its physical test scores. -/
theorem norm_cirBochnerFluxSource_priceShift_sub_le (L σ : ℝ → B) :
    let P := cirPriceShiftFluxPair hν hr j h heavy
    let Q := cirClosedEnergyGraph_priceShiftDual hν hr j h heavy
    let L' (t : ℝ) := cirPriceShiftTestScore hν hr j h heavy false (L t)
    let σ' (t : ℝ) := cirPriceShiftTestScore hν hr j h heavy true (σ t)
    let A (t : ℝ) : (H × H) →L[ℝ] V →L[ℝ] ℝ := cirPhysicalFluxPairSource hν hr j heavy (L t) (σ t)
    let B' (t : ℝ) : (H × H) →L[ℝ] V →L[ℝ] ℝ := cirPhysicalFluxPairSource hν hr j heavy (L' t) (σ' t)
    ∀ (hA : AEStronglyMeasurable A τ) (_hB : AEStronglyMeasurable B' τ)
      (C D K : ℝ≥0) (hC : ∀ᵐ t ∂τ, ‖A t‖ ≤ C) (_hD : ∀ᵐ t ∂τ, ‖B' t‖ ≤ D)
      (_hK : ∀ᵐ t ∂τ,
        ‖cirFluxTestScoreCoefficientMap hν hr j heavy false‖*‖L' t-L t‖+
          ‖cirFluxTestScoreCoefficientMap hν hr j heavy true‖*‖σ' t-σ t‖ ≤ K)
      (f : Lp (H × H) 2 τ),
    let F := lpOperatorFamily A hA C hC f
    ‖Q.compLpL 2 τ F-F‖ ≤ (D : ℝ)*‖P.compLpL 2 τ f-f‖+K*‖f‖ := by
  intro P Q L' σ' A B' hA hB C D K hC hD hK f
  have hEq : ∀ᵐ t ∂τ, Q.comp (A t) = (B' t).comp P := ae_of_all _ fun t => by
    apply ContinuousLinearMap.ext
    intro x
    exact cirPhysicalFluxPairSource_priceShift hν hr j heavy h (L t) (σ t) x
  have hAB : ∀ᵐ t ∂τ, ‖B' t-A t‖ ≤ K := by
    filter_upwards [hK] with t ht
    exact (norm_cirPhysicalFluxPairSource_sub_le hν hr j heavy (L t) (L' t) (σ t) (σ' t)).trans ht
  exact norm_lpOperatorFamily_transposed_sub_apply_le P Q A B' hA hB C D K hC hD hAB hEq f

end

end DufetelleMath.MathematicalFinance
