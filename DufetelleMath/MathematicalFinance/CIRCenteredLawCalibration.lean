/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.CIRCenteredLawConditionalMoment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import DufetelleMath.MathematicalFinance.CIRPhysicalDensityFactorMoments

/-! From the relative-state gamma moment to exact conditional-variance calibration. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace DufetelleMath.MathematicalFinance

local notation "𝓜" => MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance

/-- The factor-moment quotient calibrates the variance under the physical
CIR density law. The price marginal and conditional factor expectation
use the same centered relative state. -/
theorem cirCenteredRelativeDensity_condExp_calibratedVariance {ν rate : ℝ}
    (hν : 1 < ν) (hr : 0 < rate) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (u : ℝ × ℝ → ℝ) (hu : Measurable u) (hu₂ : MemLp u 2 (Q.prod (gammaMeasure ν rate)))
    (hpos : ∀ᵐ z ∂Q.prod (gammaMeasure ν rate), 0 ≤ 1+u z)
    (hcenter : ∀ᵐ x ∂Q, Integrable (fun y => u (x,y)) (gammaMeasure ν rate) ∧
      (∫ y, u (x,y) ∂gammaMeasure ν rate) = 0)
    (a : ℝ → ℝ) (ha : Measurable a) :
    let γ := gammaMeasure ν rate
    let ρ := (Q.prod γ).withDensity (fun z => ENNReal.ofReal (1+u z))
    let m (x : ℝ) := ∫ y, y*(1+u (x,y)) ∂γ
    let r (z : ℝ × ℝ) := a z.1/m z.1*z.2
    (∀ᵐ x ∂Q, 0 < m x) → Integrable r ρ →
    ρ[r | MeasurableSpace.comap (Prod.fst : ℝ × ℝ → ℝ) inferInstance] =ᵐ[ρ] fun z => a z.1 := by
  intro γ ρ m r hM hrI
  have hLaw := cirCenteredRelativeDensity_priceMarginal (lt_trans zero_lt_one hν) hr Q u hu hpos hcenter
  have hMap : ρ.map Prod.fst = Q := hLaw.1
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure (lt_trans zero_lt_one hν) hr
  let _ : IsProbabilityMeasure ρ := hLaw.2
  let f (z : ℝ × ℝ) := a z.1/m z.1
  let g : ℝ × ℝ → ℝ := Prod.snd
  have hm : Measurable m := ((measurable_snd.mul (measurable_const.add hu)).stronglyMeasurable.integral_prod_right').measurable
  have hf : StronglyMeasurable[𝓜] f := ((ha.div hm).comp (comap_measurable Prod.fst)).stronglyMeasurable
  have hg : Integrable g ρ := by
    have hb := integrable_cirRelativeDensity_factor_pow (lt_trans zero_lt_one hν) hr Q u hu hu₂ hpos 1
    simpa only [pow_one] using hb
  have hF : ρ[r | 𝓜] =ᵐ[ρ] f * ρ[g | 𝓜] :=
    condExp_mul_of_stronglyMeasurable_left hf hrI hg
  have hc : (fun z : ℝ × ℝ => m z.1) =ᵐ[ρ] ρ[g | 𝓜] :=
    cirCenteredRelativeDensity_condExp_factor hν hr Q u hu hu₂ hpos hcenter
  have hMP : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) ρ Q := ⟨measurable_fst,hMap⟩
  refine hF.trans ?_
  filter_upwards [hc,hMP.quasiMeasurePreserving.ae hM] with z hz hp
  change f z*ρ[g | 𝓜] z = a z.1
  rw [← hz]
  exact div_mul_cancel₀ _ (ne_of_gt hp)

end DufetelleMath.MathematicalFinance
