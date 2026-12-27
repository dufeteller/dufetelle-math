/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredLawCalibration
import DufetelleMath.MathematicalFinance.CIRCenteredFactorMomentFormula

/-! Absolute integrability and calibration of the physical variance quotient. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The factor-moment quotient has exactly the absolute first moment of
its price target. A positive conditional factor mean suffices for integrability. -/
theorem cirCenteredRelativeDensity_calibratedVariance_integrable {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (u : ℝ × ℝ → ℝ) (hu : Measurable u) (hu₂ : MemLp u 2 (Q.prod (gammaMeasure ν rate)))
    (hpos : ∀ᵐ z ∂Q.prod (gammaMeasure ν rate), 0 ≤ 1+u z)
    (hcenter : ∀ᵐ x ∂Q, Integrable (fun y => u (x,y)) (gammaMeasure ν rate) ∧
      (∫ y, u (x,y) ∂gammaMeasure ν rate) = 0)
    (a : ℝ → ℝ) (ha : Measurable a) (haI : Integrable a Q) :
    let γ := gammaMeasure ν rate
    let ρ := (Q.prod γ).withDensity (fun z => ENNReal.ofReal (1+u z))
    let m (x : ℝ) := ∫ y, y*(1+u (x,y)) ∂γ
    let r (z : ℝ × ℝ) := a z.1/m z.1*z.2
    Integrable r ρ ∧
    (∫ z, |r z| ∂ρ) = ∫ x, |a x| ∂Q := by
  intro γ ρ m r
  let ν₀ := lt_trans zero_lt_one hν
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure ν₀ hr
  let μ := Q.prod γ
  let p (z : ℝ × ℝ) := 1+u z
  let b (z : ℝ × ℝ) := z.2*p z
  let c (x : ℝ) := a x/m x
  let f (z : ℝ × ℝ) := r z*p z
  have hp : Measurable p := measurable_const.add hu
  have hb : Measurable b := measurable_snd.mul hp
  have hm : Measurable m := hb.stronglyMeasurable.integral_prod_right'.measurable
  have hc : Measurable c := ha.div hm
  have hf : Measurable f := ((hc.comp measurable_fst).mul measurable_snd).mul hp
  have hp₂ : MemLp p 2 μ := (memLp_const (1 : ℝ)).add hu₂
  have hy₂ : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 μ := by
    refine (memLp_two_iff_integrable_sq measurable_snd.aestronglyMeasurable).mpr ?_
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod
      (memLp_cirGammaFactor ν₀ hr).integrable_sq
  have hbI : Integrable b μ := hy₂.integrable_mul hp₂
  have hM : ∀ᵐ x ∂Q, 0 < m x :=
    (cirCenteredFactorMoment_eq_reference_mul hν hr Q u hu hu₂ hpos
      (hcenter.mono fun _ hx => hx.2)).mono fun _ hx => hx.1
  have hFib : (fun x => ∫ y, ‖f (x,y)‖ ∂γ) =ᵐ[Q] (fun x => |a x|) := by
    filter_upwards [hM,Measure.ae_ae_of_ae_prod hpos] with x hx hpx
    have he : (∫ y, ‖f (x,y)‖ ∂γ) = ∫ y, |c x| * b (x,y) ∂γ := by
      apply integral_congr_ae
      filter_upwards [ae_nonneg_gammaMeasure ν rate,hpx] with y hy hp'
      change ‖c x*y*p (x,y)‖ = |c x| * (y*p (x,y))
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hy,abs_of_nonneg hp',mul_assoc]
    rw [he,integral_const_mul]
    change |a x/m x| * m x = |a x|
    rw [abs_div,abs_of_pos hx,div_mul_cancel₀ _ (ne_of_gt hx)]
  have hfI : Integrable f μ := (integrable_prod_iff hf.aestronglyMeasurable).mpr
    ⟨hbI.prod_right_ae.mono fun x hx => by
      refine (hx.const_mul (c x)).congr (ae_of_all _ fun y => ?_)
      change c x*(y*p (x,y)) = c x*y*p (x,y)
      exact (mul_assoc _ _ _).symm,
      haI.abs.congr hFib.symm⟩
  have hD : ∀ᵐ z ∂μ, ENNReal.ofReal (p z) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hFun : (fun z => r z*(ENNReal.ofReal (p z)).toReal) =ᵐ[μ] f :=
    hpos.mono fun z hz => congrArg (r z*·) (ENNReal.toReal_ofReal hz)
  refine ⟨(integrable_withDensity_iff hp.ennreal_ofReal hD).mpr (hfI.congr hFun.symm),?_⟩
  calc
    (∫ z, |r z| ∂ρ) = ∫ z, ‖f z‖ ∂μ := by
      rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal hD]
      apply integral_congr_ae
      filter_upwards [hpos] with z hz
      change (ENNReal.ofReal (p z)).toReal * |r z| = ‖r z*p z‖
      have hpz : 0 ≤ p z := hz
      calc
        _ = p z * |r z| := congrArg (· * |r z|) (ENNReal.toReal_ofReal hpz)
        _ = |r z| * p z := mul_comm _ _
        _ = |r z| * |p z| := congrArg (|r z| * ·) (abs_of_nonneg hpz).symm
        _ = ‖r z*p z‖ := (abs_mul (r z) (p z)).symm
    _ = ∫ x, ∫ y, ‖f (x,y)‖ ∂γ ∂Q := integral_prod _ hfI.norm
    _ = ∫ x, |a x| ∂Q := integral_congr_ae hFib

/-- The calibrated variance under the physical CIR law has the prescribed
conditional expectation for any integrable measurable price target. -/
theorem cirCenteredRelativeDensity_calibrates_integrableVariance {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (u : ℝ × ℝ → ℝ) (hu : Measurable u) (hu₂ : MemLp u 2 (Q.prod (gammaMeasure ν rate)))
    (hpos : ∀ᵐ z ∂Q.prod (gammaMeasure ν rate), 0 ≤ 1+u z)
    (hcenter : ∀ᵐ x ∂Q, Integrable (fun y => u (x,y)) (gammaMeasure ν rate) ∧
      (∫ y, u (x,y) ∂gammaMeasure ν rate) = 0)
    (a : ℝ → ℝ) (ha : Measurable a) (haI : Integrable a Q) :
    let γ := gammaMeasure ν rate
    let ρ := (Q.prod γ).withDensity (fun z => ENNReal.ofReal (1+u z))
    let m (x : ℝ) := ∫ y, y*(1+u (x,y)) ∂γ
    let r (z : ℝ × ℝ) := a z.1/m z.1*z.2
    ρ[r | MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] =ᵐ[ρ] fun z => a z.1 :=
  cirCenteredRelativeDensity_condExp_calibratedVariance hν hr Q u hu hu₂ hpos hcenter a ha
    ((cirCenteredFactorMoment_eq_reference_mul hν hr Q u hu hu₂ hpos
      (hcenter.mono fun _ hx => hx.2)).mono fun _ hx => hx.1)
    (cirCenteredRelativeDensity_calibratedVariance_integrable hν hr Q u hu hu₂ hpos hcenter a ha haI).1

end DufetelleMath.MathematicalFinance
