/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRNormalizedGammaMoments
import DufetelleMath.MathematicalFinance.CIRMovingGammaTests
import Foundations.MeasureTheory.CalibratedMass

/-! From the normalized gamma moment in the CIR flux to the physical factor moment. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

/-- The factor-moment correction in the relative CIR flux is the physical
conditional numerator divided by the unperturbed gamma mean. With a
nonnegative centered density that numerator is strictly positive. -/
theorem cirCenteredFactorMoment_eq_reference_mul {ν rate : ℝ} (hν : 1 < ν) (hr : 0 < rate)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (u : ℝ × ℝ → ℝ) (hu : Measurable u)
    (hu₂ : MemLp u 2 (Q.prod (gammaMeasure ν rate)))
    (hpos : ∀ᵐ z ∂Q.prod (gammaMeasure ν rate), 0 ≤ 1+u z)
    (hcenter : ∀ᵐ x ∂Q, (∫ y, u (x,y) ∂gammaMeasure ν rate) = 0) :
    let γ := gammaMeasure ν rate
    let m (y : ℝ) := y/(ν/rate)
    ∀ᵐ x ∂Q, 0 < (∫ y, y*(1+u (x,y)) ∂γ) ∧
      (∫ y, y*(1+u (x,y)) ∂γ) = (ν/rate)*(1+∫ y, m y*u (x,y) ∂γ) := by
  intro γ m
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let _ : NullSingletonClass γ := by dsimp only [γ,gammaMeasure]; infer_instance
  let κ := ν/rate
  have hk : 0 < κ := div_pos (lt_trans zero_lt_one hν) hr
  have hh := cirGammaNormalizedWeight_moments hν hr
  have hm : MemLp m 2 γ := hh.1
  have hm₁ : ∫ y, m y ∂γ = 1 := hh.2.1
  have hγ : ∀ᵐ y ∂γ, 0 < y := by
    filter_upwards [ae_nonneg_gammaMeasure ν rate,γ.ae_ne (0 : ℝ)] with y hy hn
    exact lt_of_le_of_ne hy hn.symm
  filter_upwards [hu₂.integrable_sq.prod_right_ae,hcenter,Measure.ae_ae_of_ae_prod hpos] with x hx hC hp
  let v (y : ℝ) := u (x,y)
  have hv : MemLp v 2 γ := (memLp_two_iff_integrable_sq
    (hu.comp measurable_prodMk_left).aestronglyMeasurable).mpr hx
  have hvi := hv.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hmi := hm.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hmv := hm.integrable_mul hv
  have hI : Integrable (fun y => y*(1+v y)) γ := by
    refine ((hmi.add hmv).const_mul κ).congr (ae_of_all _ fun y => ?_)
    change κ*(m y+m y*v y) = y*(1+v y)
    change κ*(y/κ+y/κ*v y) = y*(1+v y)
    field_simp [hk.ne']
  refine ⟨?_,?_⟩
  · apply LSV.Calibration.weighted_integral_positive (fun y => 1+v y) id hp (hγ.mono fun _ hy _ => hy) hI
    rw [integral_add (integrable_const 1) hvi,hC]
    simp
  · have he : (fun y => y*(1+v y)) = fun y => κ*(m y+m y*v y) := by
      funext y
      change y*(1+v y) = κ*(y/κ+y/κ*v y)
      field_simp [hk.ne']
    change (∫ y, y*(1+v y) ∂γ) = κ*(1+∫ y, m y*v y ∂γ)
    have hsum : (∫ y, m y + m y*v y ∂γ) = (∫ y, m y ∂γ)+(∫ y, m y*v y ∂γ) :=
      integral_add hmi hmv
    rw [he,integral_const_mul,hsum,hm₁]

end DufetelleMath.MathematicalFinance
