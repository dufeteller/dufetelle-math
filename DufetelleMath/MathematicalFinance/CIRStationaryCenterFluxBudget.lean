/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRUniformFluxCoefficientNorms
import Foundations.Analysis.TimeContinuousImageGraph

/-! A short-time bound for the normalized stationary CIR source at the center. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.Analysis

variable {ν rate T : ℝ} (hν : 1 < ν) (hr : 0 < rate) (j : ℝ) (heavy : Bool)

local notation "μe" => cirEnergyMeasure ν rate j heavy
local notation "w" => volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight j)
local notation "H" => (Lp ℝ 2 μe : Type)
local notation "H₀" => (Lp ℝ 2 w : Type)
local notation "τ" => volume.restrict (Ioc (0 : ℝ) T)

/-- The two price coefficients of the stationary center defect lift with
profiles `√m` and `√y` in the normalized flux coordinates. -/
noncomputable def cirStationaryCenterFluxPairMap : H₀ × H₀ →L[ℝ] H × H :=
  let L := cirRankOneFactorLift hν hr j heavy false
  let r := Real.sqrt (ν/rate)
  (L.comp (ContinuousLinearMap.fst ℝ H₀ H₀)).prod
    ((r • L).comp (ContinuousLinearMap.snd ℝ H₀ H₀))

/-- The norm of the center-defect factor lift is uniform in the price band
and valid at both stationary factor weights. -/
theorem norm_cirStationaryCenterFluxPairMap_le :
    ‖cirStationaryCenterFluxPairMap hν hr j heavy‖ ≤
      cirRankOneLiftBudget ν rate false*max 1 (Real.sqrt (ν/rate)) := by
  let L := cirRankOneFactorLift hν hr j heavy false
  let r := Real.sqrt (ν/rate)
  let K := cirRankOneLiftBudget ν rate false
  let C := K*max 1 r
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hC : 0 ≤ C := mul_nonneg hK (zero_le_one.trans (le_max_left _ _))
  have hL : ‖L‖ ≤ K := norm_cirRankOneFactorLift_uniform_le hν hr j heavy false
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun f => ?_
  change max ‖L f.1‖ ‖r • L f.2‖ ≤ C*‖f‖
  apply max_le
  · calc
      _ ≤ K*‖f.1‖ := L.le_of_opNorm_le hL _
      _ ≤ K*‖f‖ := mul_le_mul_of_nonneg_left (norm_fst_le f) hK
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        dsimp only [C]; exact le_mul_of_one_le_right hK (le_max_left _ _)) (norm_nonneg _)
  · rw [norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ r*(K*‖f.2‖) := mul_le_mul_of_nonneg_left (L.le_of_opNorm_le hL _) (Real.sqrt_nonneg _)
      _ ≤ r*(K*‖f‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_snd_le f) hK) (Real.sqrt_nonneg _)
      _ = K*r*‖f‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) hK) (norm_nonneg _)

/-- The factor lift represents the normalized physical center currents. -/
theorem cirStationaryCenterFluxPairMap_ae (f : H₀ × H₀) :
    let F := cirStationaryCenterFluxPairMap hν hr j heavy f
    ∀ᵐ z ∂μe, F.1 z = f.1 z.1*Real.sqrt (rate*z.2/ν) ∧
      F.2 z = f.2 z.1*Real.sqrt z.2 := by
  intro F
  let L := cirRankOneFactorLift hν hr j heavy false
  let r := Real.sqrt (ν/rate)
  filter_upwards [cirRankOneFactorLift_ae hν hr j heavy false f.1,
    cirRankOneFactorLift_ae hν hr j heavy false f.2,Lp.coeFn_smul r (L f.2)] with z h₁ h₂ hs
  change L f.1 z = _ ∧ (r • L f.2 : H) z = _
  refine ⟨h₁,?_⟩
  rw [hs,Pi.smul_apply,smul_eq_mul,h₂]
  simp only [Bool.false_eq_true,ite_false]
  have he : r*Real.sqrt (rate*z.2/ν) = Real.sqrt z.2 := by
    change Real.sqrt (ν/rate)*_ = _
    rw [← Real.sqrt_mul (by positivity : 0 ≤ ν/rate)]
    congr 1
    field_simp [hr.ne',show ν ≠ 0 by linarith]
  calc
    _ = f.2 z.1*(r*Real.sqrt (rate*z.2/ν)) := by ring
    _ = _ := congrArg (f.2 z.1 * ·) he

/-- The normalized source has the physical center currents at almost every
space-time point of each stationary localization. -/
theorem cirStationaryCenterFluxPair_time_ae (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T,H₀ × H₀)) :
    let F := (cirStationaryCenterFluxPairMap hν hr j heavy).compLpL 2 τ (clampedContinuousTimeToLp hT f)
    ∀ᵐ t ∂τ, ∀ᵐ z ∂μe,
      (F t).1 z = (f (clampTimeInterval hT t)).1 z.1*Real.sqrt (rate*z.2/ν) ∧
      (F t).2 z = (f (clampTimeInterval hT t)).2 z.1*Real.sqrt z.2 := by
  intro F
  let L := cirStationaryCenterFluxPairMap hν hr j heavy
  let X := clampedContinuousTimeToLp hT f
  filter_upwards [L.coeFn_compLpL X, clampedContinuousTimeToLp_ae hT f] with t h₁ h₂
  change F t = L (X t) at h₁
  change X t = f (clampTimeInterval hT t) at h₂
  rw [h₁,h₂]
  exact cirStationaryCenterFluxPairMap_ae hν hr j heavy _

/-- Continuous price fields at the stationary reference give a normalized
center source with a uniform square-root horizon bound. -/
theorem norm_cirStationaryCenterFluxPair_time_le (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T,H₀ × H₀)) :
    ‖(cirStationaryCenterFluxPairMap hν hr j heavy).compLpL 2 τ (clampedContinuousTimeToLp hT f)‖ ≤
      (cirRankOneLiftBudget ν rate false*max 1 (Real.sqrt (ν/rate)))*Real.sqrt T*‖f‖ := by
  let L := cirStationaryCenterFluxPairMap hν hr j heavy
  let C := cirRankOneLiftBudget ν rate false*max 1 (Real.sqrt (ν/rate))
  have hC : 0 ≤ C := (norm_nonneg L).trans (norm_cirStationaryCenterFluxPairMap_le hν hr j heavy)
  have h := (L.compLpL 2 τ).le_of_opNorm_le
    (L.norm_compLpL_le.trans (norm_cirStationaryCenterFluxPairMap_le hν hr j heavy)) (clampedContinuousTimeToLp hT f)
  exact (h.trans (mul_le_mul_of_nonneg_left (norm_clampedContinuousTimeToLp_le hT f) hC)).trans_eq (by ring)

end DufetelleMath.MathematicalFinance
