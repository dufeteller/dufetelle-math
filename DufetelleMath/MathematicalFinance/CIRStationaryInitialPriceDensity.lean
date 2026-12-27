/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRPriceBandScoreSmooth
import DufetelleMath.MathematicalFinance.CIRFiniteEnergyMeasure

/-! The normalized stationary reference price and its physical horizontal drift. -/

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace DufetelleMath.MathematicalFinance

/-- The unnormalized stationary price shape of Theorem 19.1. -/
noncomputable def cirStationaryRawPriceDensity (b x : ℝ) : ℝ :=
  Real.exp (-b*Real.sqrt (1+x^2))

/-- The same price shape normalized to unit mass. -/
noncomputable def cirStationaryPriceDensity (b x : ℝ) : ℝ :=
  (∫ y : ℝ, cirStationaryRawPriceDensity b y)⁻¹*cirStationaryRawPriceDensity b x

private theorem continuous_cirStationaryRawPriceDensity (b : ℝ) : Continuous (cirStationaryRawPriceDensity b) :=
  Real.continuous_exp.comp (((continuous_const.add (continuous_id.pow 2)).sqrt).const_mul (-b))

/-- Every stationary reference price profile with the specified decay is integrable. -/
theorem integrable_cirStationaryRawPriceDensity {b : ℝ} (hb : 1 ≤ b) : Integrable (cirStationaryRawPriceDensity b) := by
  let w := volume.withDensity (ENNReal.ofReal ∘ cirPriceBandWeight 0)
  let : IsFiniteMeasure w := cirPriceBandMeasure_finite 0
  have hw : Integrable (cirPriceBandWeight 0) := by
    have hpos : 0 ≤ᵐ[(volume : Measure ℝ)] cirPriceBandWeight 0 := ae_of_all _ fun _ => Real.exp_nonneg _
    refine ⟨(contDiff_cirPriceBandWeight 0).continuous.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hpos).mpr ?_⟩
    simpa only [w,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,Function.comp_apply]
      using (measure_lt_top w univ)
  apply hw.mono' (continuous_cirStationaryRawPriceDensity b).aestronglyMeasurable
  apply ae_of_all _
  intro x
  change ‖Real.exp (-b*Real.sqrt (1+x^2))‖ ≤ cirPriceBandWeight 0 x
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  rw [sub_zero,neg_mul,neg_le_neg_iff]
  exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hb

/-- The normalized initial price is strictly positive and has mass one. -/
theorem cirStationaryPriceDensity_positive_and_mass {b : ℝ} (hb : 1 ≤ b) :
    (∀ x, 0 < cirStationaryPriceDensity b x) ∧ Integrable (cirStationaryPriceDensity b) ∧
      (∫ x, cirStationaryPriceDensity b x) = 1 := by
  have hi := integrable_cirStationaryRawPriceDensity hb
  have hp (x : ℝ) : 0 < cirStationaryRawPriceDensity b x := Real.exp_pos _
  have hI : 0 < ∫ x, cirStationaryRawPriceDensity b x := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi).mpr
    have hfull : Function.support (cirStationaryRawPriceDensity b) = univ :=
      eq_univ_of_forall (fun x => (hp x).ne')
    rw [hfull]
    simp
  refine ⟨fun x => mul_pos (inv_pos.mpr hI) (hp x),hi.const_mul _,?_⟩
  simp only [cirStationaryPriceDensity,integral_const_mul,inv_mul_cancel₀ hI.ne']

/-- The normalization leaves the logarithmic derivative unchanged. -/
theorem deriv_cirStationaryPriceDensity_div {b : ℝ} (hb : 1 ≤ b) (x : ℝ) :
    deriv (cirStationaryPriceDensity b) x / cirStationaryPriceDensity b x = b*cirPriceBandScore 0 x := by
  have h := ((cirPriceBandWeight_logDeriv 0 x).1.const_mul b).exp
  have he : (fun y : ℝ => Real.exp (b*Real.log (cirPriceBandWeight 0 y))) = cirStationaryRawPriceDensity b := by
    funext y
    simp only [cirPriceBandWeight,Real.log_exp,sub_zero,cirStationaryRawPriceDensity,mul_neg,neg_mul]
  rw [he] at h
  have hraw : HasDerivAt (cirStationaryRawPriceDensity b)
      (cirStationaryRawPriceDensity b x*(b*cirPriceBandScore 0 x)) x := by
    have hx := congrFun he x
    rw [hx] at h
    exact h
  have hD := hraw.const_mul ((∫ y : ℝ, cirStationaryRawPriceDensity b y)⁻¹)
  have hD' : HasDerivAt (cirStationaryPriceDensity b)
      (cirStationaryPriceDensity b x*(b*cirPriceBandScore 0 x)) x := by
    change HasDerivAt (fun y => (∫ z : ℝ, cirStationaryRawPriceDensity b z)⁻¹*cirStationaryRawPriceDensity b y) _ x
    simpa only [cirStationaryPriceDensity,mul_assoc] using hD
  rw [hD'.deriv]
  exact mul_div_cancel_left₀ _ ((cirStationaryPriceDensity_positive_and_mass hb).1 x).ne'

/-- The physical lower-order horizontal coefficient at constant market variance. -/
noncomputable def cirStationaryPriceDrift (a b x : ℝ) : ℝ :=
  (a/2)*(1+b*cirPriceBandScore 0 x)

/-- The coefficient has the normalization prescribed by the reference price. -/
theorem cirStationaryPriceDrift_eq {b : ℝ} (hb : 1 ≤ b) (a x : ℝ) :
    cirStationaryPriceDrift a b x = (a/2)*(1+deriv (cirStationaryPriceDensity b) x / cirStationaryPriceDensity b x) := by
  rw [deriv_cirStationaryPriceDensity_div hb]
  rfl

/-- The drift coefficient is smooth in price. -/
theorem contDiff_cirStationaryPriceDrift (a b : ℝ) : ContDiff ℝ ⊤ (cirStationaryPriceDrift a b) :=
  contDiff_const.mul (contDiff_const.add (contDiff_const.mul (contDiff_cirPriceBandScore 0)))

/-- The explicit stationary price slope meets the small-variance Gårding budget. -/
theorem abs_cirStationaryPriceDrift_add_deriv_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    |cirStationaryPriceDrift a b x|+|deriv (cirStationaryPriceDrift a b) x| ≤ (1/2+b)*a := by
  have hS : |cirPriceBandScore 0 x| ≤ 1 := by simpa only [Real.norm_eq_abs] using norm_cirPriceBandScore_le 0 x
  have hS' : |deriv (cirPriceBandScore 0) x| ≤ 1 := by
    let r := Real.sqrt (1+(x-0)^2)
    have hr : 1 ≤ r := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1+(x-0)^2 from le_add_of_nonneg_right (sq_nonneg _))
    have hp : 0 < r^3 := pow_pos (zero_lt_one.trans_le hr) _
    rw [(hasDerivAt_cirPriceBandScore 0 x).deriv]
    change |-1/(r^3)| ≤ 1
    rw [abs_div,abs_of_pos hp,abs_neg,abs_one,div_le_one hp]
    exact one_le_pow₀ hr
  have hD : HasDerivAt (cirStationaryPriceDrift a b) ((a/2)*(b*deriv (cirPriceBandScore 0) x)) x :=
    (((hasDerivAt_cirPriceBandScore 0 x).differentiableAt.hasDerivAt.const_mul b).const_add 1).const_mul (a/2)
  rw [hD.deriv,cirStationaryPriceDrift,abs_mul,abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ a/2 by positivity),abs_of_nonneg hb]
  have h₁ : |1+b*cirPriceBandScore 0 x| ≤ 1+b := by
    refine (abs_add_le ..).trans ?_
    rw [abs_one,abs_mul,abs_of_nonneg hb]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hS hb).trans_eq (mul_one b))
  calc
    _ ≤ (a/2)*(1+b)+(a/2)*(b*1) := add_le_add
      (mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS' hb) (by positivity))
    _ = _ := by ring

end DufetelleMath.MathematicalFinance
