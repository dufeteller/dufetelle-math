/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRTranslatedBochnerLoad
import DufetelleMath.MathematicalFinance.CIRUniformSpatialCoefficientBudget
import Foundations.Analysis.ConstantBochnerTimeNorm

/-! Center-independent dual load bounds for the stationary CIR equation. -/

open Filter MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

noncomputable local instance cirUniformLoadGraphGroup (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedAddCommGroup ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedAddCommGroup

noncomputable local instance cirUniformLoadGraphSpace (ν rate : ℝ) (μ : Measure (ℝ × ℝ))
    [IsLocallyFiniteMeasure μ] : NormedSpace ℝ ↥(cirClosedEnergyGraph ν rate μ) :=
  (cirClosedEnergyGraph ν rate μ).normedSpace

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)
  [IsLocallyFiniteMeasure (cirEnergyMeasure ν rate j heavy)]

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "τ" => volume.restrict (Ioc 0 T)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "B" => (Lp ℝ ⊤ μe : Type)
local notation "W" => (Lp B ⊤ τ : Type)
local notation "F" => (Lp (H × H) 2 τ : Type)
local notation "C" => fun M : ℝ≥0 => 2+(Real.sqrt (rate/ν)+1)*cirHardyMultiplierBudget ν rate false*M

/-- The unshifted physical flux load has a single dual bound at either
stationary weight, with a constant independent of price localization. -/
theorem norm_cirBochnerTranslatedFluxLoad_zero_uniform_le (L σ : W) (f : F) (M : ℝ≥0)
    (hL : ‖L‖ ≤ M) (hσ : ‖σ‖ ≤ M) :
    ‖cirBochnerTranslatedFluxLoad hν hr j heavy L σ f 0‖ ≤ C M*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [cirBochnerTranslatedFluxLoad_ae hν hr j heavy L σ f 0,
    ae_norm_le_boundedBochnerClass L,ae_norm_le_boundedBochnerClass σ] with t hf hLt hσt
  let R := cirPhysicalFluxPairSource hν hr j heavy (L t) (σ t)
  have he : cirBochnerTranslatedFluxLoad hν hr j heavy L σ f 0 t = R (f t) := by
    simpa only [cirPriceShiftTestScore_zero,cirPriceShiftFluxPair_zero,ContinuousLinearMap.id_apply] using hf
  have hR : ‖R‖ ≤ cirPhysicalFluxPairSourceBound hν hr j heavy M := by
    refine (norm_cirPhysicalFluxPairSource_le hν hr j heavy (L t) (σ t)).trans ?_
    change _ ≤ ‖cirClosedEnergyGraph_component ν rate μe 1‖+‖cirFluxTestScoreCoefficientMap hν hr j heavy false‖*M +
      (‖cirClosedEnergyGraph_component ν rate μe 2‖+‖cirFluxTestScoreCoefficientMap hν hr j heavy true‖*M)
    gcongr
    · exact hLt.trans hL
    · exact hσt.trans hσ
  rw [he]
  exact (R.le_opNorm (f t)).trans (mul_le_mul_of_nonneg_right
    (hR.trans (cirPhysicalFluxPairSourceBound_uniform_le hν hr j heavy M)) (norm_nonneg (f t)))

/-- In particular, a stationary normalized defect has a dual norm bounded
by the square root of the time interval times the spatial flux budget. -/
theorem norm_cirBochnerConstantFluxLoad_zero_uniform_le (hT : 0 ≤ T) (L σ : W) (f : H × H) (M : ℝ≥0)
    (hL : ‖L‖ ≤ M) (hσ : ‖σ‖ ≤ M) :
    ‖cirBochnerTranslatedFluxLoad hν hr j heavy L σ ((memLp_const (μ := τ) (p := 2) f).toLp (fun _ => f)) 0‖ ≤
      C M*Real.sqrt T*‖f‖ := by
  exact (norm_cirBochnerTranslatedFluxLoad_zero_uniform_le hν hr j heavy L σ _ M hL hσ).trans_eq (by
    rw [norm_toLp_constant_on_initialInterval T hT f,mul_assoc])

end DufetelleMath.MathematicalFinance
