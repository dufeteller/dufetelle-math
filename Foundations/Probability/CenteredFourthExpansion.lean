/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Ring

/-! The fourth central moment expressed in four direct moments. -/

open MeasureTheory

namespace DufetelleMath.Probability

variable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]

/-- Expansion of the fourth moment about one for a unit-mean random variable. -/
theorem integral_sub_one_pow_four {f : α → ℝ}
    (h1 : Integrable f ν) (h2 : Integrable (fun x => (f x)^2) ν)
    (h3 : Integrable (fun x => (f x)^3) ν) (h4 : Integrable (fun x => (f x)^4) ν)
    (hMean : (∫ x, f x ∂ν) = 1) :
    (∫ x, (f x-1)^4 ∂ν) = (∫ x, (f x)^4 ∂ν) - 4*(∫ x, (f x)^3 ∂ν) +
      6*(∫ x, (f x)^2 ∂ν) - 3 := by
  have e (x : α) : (f x-1)^4 = f x^4-4*f x^3+6*f x^2-4*f x+1 := by ring
  simp_rw [e]
  rw [integral_add (f := fun x => f x^4-4*f x^3+6*f x^2-4*f x) (g := fun _ => 1)
      (((h4.sub (h3.const_mul 4)).add (h2.const_mul 6)).sub (h1.const_mul 4)) (integrable_const _),
    integral_sub (f := fun x => f x^4-4*f x^3+6*f x^2) (g := fun x => 4*f x)
      ((h4.sub (h3.const_mul 4)).add (h2.const_mul 6)) (h1.const_mul 4),
    integral_add (f := fun x => f x^4-4*f x^3) (g := fun x => 6*f x^2)
      (h4.sub (h3.const_mul 4)) (h2.const_mul 6),
    integral_sub (f := fun x => f x^4) (g := fun x => 4*f x^3) h4 (h3.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul, hMean, integral_const]
  simp only [probReal_univ,one_smul]
  ring

end DufetelleMath.Probability
