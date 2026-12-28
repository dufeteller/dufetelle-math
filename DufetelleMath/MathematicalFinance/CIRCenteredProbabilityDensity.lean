/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gamma

/-! Probability and exact price marginal for a centered relative CIR density. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A nonnegative relative density with zero original-gamma perturbation
moment has the prescribed price marginal and total mass one. -/
theorem cirCenteredRelativeDensity_priceMarginal {ν rate : ℝ} (hν : 0 < ν) (hr : 0 < rate)
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (u : ℝ × ℝ → ℝ)
    (hu : Measurable u)
    (hpos : ∀ᵐ z ∂Q.prod (gammaMeasure ν rate), 0 ≤ 1+u z)
    (hcenter : ∀ᵐ x ∂Q, Integrable (fun y => u (x,y)) (gammaMeasure ν rate) ∧
      (∫ y, u (x,y) ∂gammaMeasure ν rate) = 0) :
    let ρ := (Q.prod (gammaMeasure ν rate)).withDensity (fun z => ENNReal.ofReal (1+u z))
    ρ.map Prod.fst = Q ∧ IsProbabilityMeasure ρ := by
  intro ρ
  let γ := gammaMeasure ν rate
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  let F (z : ℝ × ℝ) := ENNReal.ofReal (1+u z)
  have mF : Measurable F := (measurable_const.add hu).ennreal_ofReal
  have hmean : ∀ᵐ x ∂Q, (∫⁻ y, F (x,y) ∂γ) = 1 := by
    have H := Measure.ae_ae_of_ae_prod hpos
    filter_upwards [hcenter,H] with x hx hp
    have hI : Integrable (fun y => 1+u (x,y)) γ := (integrable_const 1).add hx.1
    change (∫⁻ y, ENNReal.ofReal (1+u (x,y)) ∂γ) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hI hp,integral_add (integrable_const 1) hx.1,hx.2]
    simp
  have hm : ρ.map Prod.fst = Q := by
    ext s hs
    change ((Q.prod γ).withDensity F).map Prod.fst s = Q s
    rw [Measure.map_apply measurable_fst hs,withDensity_apply _ (measurable_fst hs),
      ← lintegral_indicator (measurable_fst hs),lintegral_prod _ (mF.indicator (measurable_fst hs)).aemeasurable]
    rw [← setLIntegral_one,← lintegral_indicator hs]
    apply lintegral_congr_ae
    filter_upwards [hmean] with x hx
    by_cases h : x ∈ s
    · rw [indicator_of_mem h]
      have he : (fun y : ℝ => (Prod.fst ⁻¹' s).indicator F (x,y)) = fun y => F (x,y) :=
        funext fun y => indicator_of_mem (show (x,y) ∈ Prod.fst ⁻¹' s from h) _
      rw [he,hx]
    · rw [indicator_of_notMem h]
      have he : (fun y : ℝ => (Prod.fst ⁻¹' s).indicator F (x,y)) = fun _ => 0 :=
        funext fun y => indicator_of_notMem (show (x,y) ∉ Prod.fst ⁻¹' s from h) _
      simp [he]
  refine ⟨hm,⟨?_⟩⟩
  have h := congrArg (fun m : Measure ℝ => m univ) hm
  simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,measure_univ] using h

end DufetelleMath.MathematicalFinance
