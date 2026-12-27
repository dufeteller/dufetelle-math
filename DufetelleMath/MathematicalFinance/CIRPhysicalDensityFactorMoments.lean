/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations.Probability.GammaPowerMoments
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Factor moments of a nonnegative relative density in the global price pivot. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

set_option autoImplicit false

namespace DufetelleMath.MathematicalFinance

/-- A nonnegative relative density in the global reference pivot
has finite factor moments of every natural order. -/
theorem integrable_cirRelativeDensity_factor_pow {ν rate : ℝ}
    (hν : 0 < ν) (hr : 0 < rate) (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (u : ℝ × ℝ → ℝ) (hu : Measurable u)
    (hu₂ : MemLp u 2 (Q.prod (gammaMeasure ν rate)))
    (hpos : ∀ᵐ z ∂Q.prod (gammaMeasure ν rate), 0 ≤ 1+u z) (n : ℕ) :
    Integrable (fun z : ℝ × ℝ => z.2^n)
      ((Q.prod (gammaMeasure ν rate)).withDensity (fun z => ENNReal.ofReal (1+u z))) := by
  let γ := gammaMeasure ν rate
  let _ : IsProbabilityMeasure γ := isProbabilityMeasure_gammaMeasure hν hr
  let g (z : ℝ × ℝ) := z.2^n
  have hγ : Integrable (fun y : ℝ => (y^n)^2) γ := by
    rw [← show (fun y : ℝ => y^(n*2)) = (fun y : ℝ => (y^n)^2) from funext (fun y => pow_mul y n 2)]
    simpa only [Real.rpow_natCast] using DufetelleMath.Probability.integrable_gammaMeasure_rpow
      hν hr (show 0 < ν+(↑(n*2) : ℝ) from add_pos_of_pos_of_nonneg hν (by positivity))
  have hg : MemLp g 2 (Q.prod γ) := by
    refine (memLp_two_iff_integrable_sq (measurable_snd.pow_const n).aestronglyMeasurable).mpr ?_
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hγ
  have hRel : MemLp (fun z => 1+u z) 2 (Q.prod γ) := (memLp_const (1 : ℝ)).add hu₂
  have hI := hRel.integrable_mul hg
  have hm : Measurable (fun z => ENNReal.ofReal (1+u z)) :=
    (measurable_const.add hu).ennreal_ofReal
  change Integrable g ((Q.prod γ).withDensity (fun z => ENNReal.ofReal (1+u z)))
  apply (integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  refine hI.congr ?_
  filter_upwards [hpos] with z hz
  change (1+u z)*g z = (ENNReal.ofReal (1+u z)).toReal • g z
  rw [ENNReal.toReal_ofReal hz,smul_eq_mul]

end DufetelleMath.MathematicalFinance
