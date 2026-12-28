/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceDensity
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Prod

/-! Product initial law and integrable spot for the stationary CIR reference. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace DufetelleMath.MathematicalFinance

/-- The probability law of the initial log-price at the stationary reference. -/
noncomputable def cirStationaryInitialPriceLaw (b : ℝ) : Measure ℝ :=
  volume.withDensity (ENNReal.ofReal ∘ cirStationaryPriceDensity b)

/-- The stationary initial joint law uses the independent gamma entrance. -/
noncomputable def cirStationaryInitialTraceLaw (b ν rate : ℝ) : Measure (ℝ × ℝ) :=
  (cirStationaryInitialPriceLaw b).prod (gammaMeasure ν rate)

/-- The stationary price profile has an integrable exponential spot when
its positive-price tail decays faster than the spot grows. -/
theorem integrable_exp_mul_cirStationaryPriceDensity {b : ℝ} (hb : 1 < b) :
    Integrable (fun x => Real.exp x*cirStationaryPriceDensity b x) := by
  let f (x : ℝ) := Real.exp x*cirStationaryRawPriceDensity b x
  have hC : Continuous f := Real.continuous_exp.mul (by unfold cirStationaryRawPriceDensity; fun_prop)
  have hf (x : ℝ) : ‖f x‖ = Real.exp x*cirStationaryRawPriceDensity b x :=
    Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
  have hRight : IntegrableOn f (Ioi (0 : ℝ)) := by
    refine (exp_neg_integrableOn_Ioi 0 (sub_pos.mpr hb)).mono' hC.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hs : x ≤ Real.sqrt (1+x^2) := (le_abs_self x).trans
      ((Real.sqrt_sq_eq_abs x).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)))
    rw [hf,cirStationaryRawPriceDensity,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hs (zero_le_one.trans hb.le)]
  have hLeft : IntegrableOn f (Iic (0 : ℝ)) := by
    refine ((integrable_cirStationaryRawPriceDensity hb.le).integrableOn).mono' hC.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    rw [hf]
    calc
      _ ≤ 1*cirStationaryRawPriceDensity b x :=
        mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hx) (Real.exp_nonneg _)
      _ = _ := one_mul _
  have h : Integrable f := integrableOn_univ.mp (by simpa only [Iic_union_Ioi] using hLeft.union hRight)
  convert h.const_mul ((∫ y : ℝ, cirStationaryRawPriceDensity b y)⁻¹) using 1
  funext x
  dsimp only [cirStationaryPriceDensity,f]
  ring

/-- The normalized price density gives a probability measure. -/
theorem isProbabilityMeasure_cirStationaryInitialPriceLaw {b : ℝ} (hb : 1 ≤ b) :
    IsProbabilityMeasure (cirStationaryInitialPriceLaw b) := by
  have h := cirStationaryPriceDensity_positive_and_mass hb
  constructor
  rw [cirStationaryInitialPriceLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  change ∫⁻ x, ENNReal.ofReal (cirStationaryPriceDensity b x) = 1
  rw [← ofReal_integral_eq_lintegral_ofReal h.2.1 (ae_of_all _ (fun x => (h.1 x).le)),h.2.2,ENNReal.ofReal_one]

/-- The actual product entrance has unit mass and integrable spot. -/
theorem cirStationaryInitialTraceLaw_probability_and_integrableSpot {b ν rate : ℝ}
    (hb : 1 < b) (hν : 0 < ν) (hr : 0 < rate) :
    IsProbabilityMeasure (cirStationaryInitialTraceLaw b ν rate) ∧
      Integrable (fun z : ℝ × ℝ => Real.exp z.1) (cirStationaryInitialTraceLaw b ν rate) := by
  let : IsProbabilityMeasure (cirStationaryInitialPriceLaw b) := isProbabilityMeasure_cirStationaryInitialPriceLaw hb.le
  let : IsProbabilityMeasure (gammaMeasure ν rate) := isProbabilityMeasure_gammaMeasure hν hr
  refine ⟨inferInstanceAs (IsProbabilityMeasure ((cirStationaryInitialPriceLaw b).prod (gammaMeasure ν rate))),?_⟩
  have hCont : Continuous (cirStationaryPriceDensity b) := by
    unfold cirStationaryPriceDensity cirStationaryRawPriceDensity
    fun_prop
  have hp := (cirStationaryPriceDensity_positive_and_mass hb.le).1
  have h : Integrable Real.exp (cirStationaryInitialPriceLaw b) := by
    unfold cirStationaryInitialPriceLaw
    apply (integrable_withDensity_iff ((hCont.measurable.ennreal_ofReal))
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) (g := Real.exp)).2
    have hq (x : ℝ) : (ENNReal.ofReal (cirStationaryPriceDensity b x)).toReal = cirStationaryPriceDensity b x :=
      ENNReal.toReal_ofReal (hp x).le
    simpa only [Function.comp_apply,hq,smul_eq_mul,mul_comm] using integrable_exp_mul_cirStationaryPriceDensity hb
  exact h.comp_fst (ν := gammaMeasure ν rate)

end DufetelleMath.MathematicalFinance
