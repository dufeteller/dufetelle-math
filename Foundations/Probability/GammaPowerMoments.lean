/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Direct and inverse power moments of the normalized gamma factor. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace DufetelleMath.Probability

/-- A real power of a gamma variable is given by the gamma integral with
shifted shape. Both positive and negative moment orders are allowed. -/
theorem integral_gammaMeasure_rpow {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (hat : 0 < a+t) :
    (∫ x, x ^ t ∂gammaMeasure a r) = Real.Gamma (a+t) / (Real.Gamma a * r ^ t) := by
  rw [gammaMeasure, show gammaPDF a r = fun x => ENNReal.ofReal (gammaPDFReal a r x) from rfl,
    integral_withDensity_eq_integral_toReal_smul (measurable_gammaPDFReal a r).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun x => x^t)]
  simp_rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]
  let c := r ^ a / Real.Gamma a
  have he : (fun x => gammaPDFReal a r x * x ^ t) =
      (Ici 0).indicator (fun x => c * (x ^ (a-1)*Real.exp (-(r*x))*x^t)) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx),gammaPDFReal,ite_eq_left hx]
      change c * x^(a-1)*Real.exp (-(r*x))*x^t = _
      ring
    · rw [indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx),gammaPDFReal,ite_eq_right hx,zero_mul]
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
  have h :
      (∫ x in Ioi (0 : ℝ), x ^ (a-1)*Real.exp (-(r*x))*x^t) =
      ∫ x in Ioi (0 : ℝ), x ^ (a+t-1)*Real.exp (-(r*x)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hh : x^(a-1)*x^t = x^(a+t-1) := by
      rw [← Real.rpow_add hx, show a-1+t = a+t-1 by ring]
    calc
      _ = (x^(a-1)*x^t) * Real.exp (-(r*x)) := by ring
      _ = _ := by rw [hh]
  rw [h, Real.integral_rpow_mul_exp_neg_mul_Ioi hat hr]
  dsimp only [c]
  rw [Real.div_rpow zero_le_one hr.le,Real.one_rpow,Real.rpow_add hr]
  have hG : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hp : r^a ≠ 0 := (Real.rpow_pos_of_pos hr a).ne'
  have ht : r^t ≠ 0 := (Real.rpow_pos_of_pos hr t).ne'
  field_simp

/-- The allowed gamma moments genuinely exist as Bochner integrals. -/
theorem integrable_gammaMeasure_rpow {a r t : ℝ} (ha : 0 < a) (hr : 0 < r) (hat : 0 < a+t) :
    Integrable (fun x => x ^ t) (gammaMeasure a r) := by
  by_contra hn
  have h := integral_gammaMeasure_rpow ha hr hat
  rw [integral_undef hn] at h
  exact (ne_of_gt (show 0 < Real.Gamma (a+t) / (Real.Gamma a*r^t) by positivity)) h.symm

end DufetelleMath.Probability
