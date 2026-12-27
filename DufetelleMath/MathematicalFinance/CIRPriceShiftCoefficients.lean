/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceShiftTranspose
import Foundations.MeasureTheory.LpTopMultiplierContinuity

/-! Translation of the bounded physical coefficients and the localization score. -/

open Filter MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace DufetelleMath.MathematicalFinance

open DufetelleMath.MeasureTheory

variable {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate) (j h : ℝ) (heavy : Bool)

local notation "μ" => cirEnergyMeasure ν rate j heavy

include hν hr in
/-- Price shifts preserve null sets of the stationary CIR energy measure. -/
theorem quasiMeasurePreserving_cirPriceShift :
    Measure.QuasiMeasurePreserving (fun z : ℝ × ℝ => (z.1+h,z.2)) μ μ :=
  ⟨by fun_prop,Measure.absolutelyContinuous_of_le_smul (cirEnergyMeasure_map_priceShift_le hν hr j h heavy)⟩

include hν hr in
private theorem memLp_cirPriceShiftCoefficient (b : Lp ℝ ⊤ μ) :
    MemLp (fun z => b (z.1+h,z.2)) ⊤ μ := by
  let q := quasiMeasurePreserving_cirPriceShift hν hr j h heavy
  exact memLp_top_of_bound ((Lp.aestronglyMeasurable b).comp_quasiMeasurePreserving q) ‖b‖
    (q.ae (ae_norm_le_Lp_top b))

/-- Translation of the bounded coefficient field, as an actual (L^∞) class. -/
noncomputable def cirPriceShiftCoefficient (b : Lp ℝ ⊤ μ) : Lp ℝ ⊤ μ :=
  (memLp_cirPriceShiftCoefficient hν hr j h heavy b).toLp (fun z => b (z.1+h,z.2))

theorem cirPriceShiftCoefficient_ae (b : Lp ℝ ⊤ μ) :
    cirPriceShiftCoefficient hν hr j h heavy b =ᵐ[μ] fun z => b (z.1+h,z.2) :=
  (memLp_cirPriceShiftCoefficient hν hr j h heavy b).coeFn_toLp

theorem cirPriceShiftCoefficient_back_ae (b : Lp ℝ ⊤ μ) :
    (fun z => cirPriceShiftCoefficient hν hr j h heavy b (z.1-h,z.2)) =ᵐ[μ] b := by
  have he := (quasiMeasurePreserving_cirPriceShift hν hr j (-h) heavy).ae_eq_comp
    (cirPriceShiftCoefficient_ae hν hr j h heavy b)
  filter_upwards [he] with z hz
  change cirPriceShiftCoefficient hν hr j h heavy b (z.1+ -h,z.2) = b (z.1+ -h+h,z.2) at hz
  rwa [← sub_eq_add_neg,sub_add_cancel] at hz

/-- An essential pointwise bound controls the norm of a bounded coefficient. -/
theorem cirCoefficient_norm_le_of_ae {Δ : ℝ} (hΔ : 0 ≤ Δ) (b : Lp ℝ ⊤ μ)
    (hb : ∀ᵐ z ∂μ, ‖b z‖ ≤ Δ) : ‖b‖ ≤ Δ := by
  have he := eLpNormEssSup_le_of_ae_bound hb
  have hb' : eLpNorm b ⊤ μ ≤ ENNReal.ofReal Δ := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable b)]
    exact he
  have hk := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb'
  rwa [← Lp.norm_def,ENNReal.toReal_ofReal hΔ] at hk

/-- Translation does not increase the essential supremum of a coefficient. -/
theorem norm_cirPriceShiftCoefficient_le (b : Lp ℝ ⊤ μ) :
    ‖cirPriceShiftCoefficient hν hr j h heavy b‖ ≤ ‖b‖ := by
  apply cirCoefficient_norm_le_of_ae j heavy (norm_nonneg _)
  filter_upwards [cirPriceShiftCoefficient_ae hν hr j h heavy b,
    (quasiMeasurePreserving_cirPriceShift hν hr j h heavy).ae (ae_norm_le_Lp_top b)]
    with z h₀ h₁
  rw [h₀]
  exact h₁

/-- A uniformly Lipschitz price representative gives a coefficient
translation defect of at most its Lipschitz constant times the shift length. -/
theorem norm_cirPriceShiftCoefficient_sub_le (b : Lp ℝ ⊤ μ) (f : ℝ × ℝ → ℝ)
    (hf : b =ᵐ[μ] f) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hL : ∀ x y k, ‖f (x+k,y)-f (x,y)‖ ≤ Δ*|k|) :
    ‖cirPriceShiftCoefficient hν hr j h heavy b-b‖ ≤ Δ*|h| := by
  let a := cirPriceShiftCoefficient hν hr j h heavy b
  apply cirCoefficient_norm_le_of_ae j heavy (mul_nonneg hΔ (abs_nonneg _))
  filter_upwards [cirPriceShiftCoefficient_ae hν hr j h heavy b,
    (quasiMeasurePreserving_cirPriceShift hν hr j h heavy).ae_eq_comp hf,hf,Lp.coeFn_sub a b]
    with z h₀ h₁ h₂ h₃
  change a z = b (z.1+h,z.2) at h₀
  change b (z.1+h,z.2) = f (z.1+h,z.2) at h₁
  change ‖(a-b) z‖ ≤ Δ*|h|
  rw [h₃,Pi.sub_apply,h₀,h₁,h₂]
  exact hL z.1 z.2 h

private theorem memLp_cirPriceShiftScoreCorrection :
    MemLp (fun z : ℝ × ℝ => cirPriceBandScore j z.1-cirPriceBandScore j (z.1+h)) ⊤ μ := by
  have c := (cirPriceBandScore_lipschitz j).continuous
  apply memLp_top_of_bound ((c.comp continuous_fst).sub (c.comp (continuous_fst.add continuous_const))).aestronglyMeasurable
    |h|
  exact ae_of_all _ fun z => by
    have e := (cirPriceBandScore_lipschitz j).dist_le_mul z.1 (z.1+h)
    rwa [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,show z.1-(z.1+h) = -h by ring,abs_neg] at e

/-- Changing the price coordinate changes the normalized test score by a
bounded difference of logarithmic localization derivatives. -/
noncomputable def cirPriceShiftScoreCorrection (ν rate j h : ℝ) (heavy : Bool) :
    Lp ℝ ⊤ (cirEnergyMeasure ν rate j heavy) :=
  (memLp_cirPriceShiftScoreCorrection (ν := ν) (rate := rate) j h heavy).toLp
    (fun z => cirPriceBandScore j z.1-cirPriceBandScore j (z.1+h))

theorem cirPriceShiftScoreCorrection_ae :
    cirPriceShiftScoreCorrection ν rate j h heavy =ᵐ[μ]
      fun z => cirPriceBandScore j z.1-cirPriceBandScore j (z.1+h) :=
  (memLp_cirPriceShiftScoreCorrection (ν := ν) (rate := rate) j h heavy).coeFn_toLp

theorem norm_cirPriceShiftScoreCorrection_le : ‖cirPriceShiftScoreCorrection ν rate j h heavy‖ ≤ |h| := by
  apply cirCoefficient_norm_le_of_ae j heavy (abs_nonneg _)
  filter_upwards [cirPriceShiftScoreCorrection_ae (ν := ν) (rate := rate) j h heavy] with z hz
  rw [hz]
  have e := (cirPriceBandScore_lipschitz j).dist_le_mul z.1 (z.1+h)
  rwa [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,show z.1-(z.1+h) = -h by ring,abs_neg] at e

end DufetelleMath.MathematicalFinance
