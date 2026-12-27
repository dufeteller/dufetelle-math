/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! Mean and second moment of square-integrable martingale increments. -/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace DufetelleMath.Probability

/-- The second moment of a square-integrable martingale increment is the
difference of its two second moments. The increment has mean zero. -/
theorem martingale_increment_mean_and_square {Ω T : Type*} [mΩ : MeasurableSpace Ω]
    [Preorder T] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration T mΩ}
    {J : T → Ω → ℝ} (hJ : Martingale J ℱ μ) {s t : T} (hst : s ≤ t)
    (hJs : MemLp (J s) 2 μ) (hJt : MemLp (J t) 2 μ) :
    (∫ ω, J t ω - J s ω ∂μ) = 0 ∧
      (∫ ω, (J t ω - J s ω)^2 ∂μ) = (∫ ω, (J t ω)^2 ∂μ) - ∫ ω, (J s ω)^2 ∂μ := by
  have hcond := hJ.condExp_ae_eq hst
  have hfront : (∫ ω, J t ω ∂μ) = ∫ ω, J s ω ∂μ :=
    (integral_condExp (f := J t) (ℱ.le s)).symm.trans (integral_congr_ae hcond)
  have hsI := hJs.integrable one_le_two
  have htI := hJt.integrable one_le_two
  have hstI : Integrable ((J s) * (J t)) μ := memLp_one_iff_integrable.mp (hJs.mul hJt)
  have hcov : (∫ ω, J s ω * J t ω ∂μ) = ∫ ω, (J s ω)^2 ∂μ := by
    change (∫ ω, ((J s) * (J t)) ω ∂μ) = _
    rw [← integral_condExp (f := (J s) * (J t)) (ℱ.le s)]
    have hprod := condExp_mul_of_stronglyMeasurable_left (hJ.stronglyMeasurable s) hstI htI
    refine integral_congr_ae (hprod.trans ?_)
    filter_upwards [hcond] with ω hω
    change J s ω * (μ[J t | ℱ s]) ω = (J s ω)^2
    rw [hω,pow_two]
  constructor
  · rw [integral_sub htI hsI,hfront,sub_self]
  · have he (ω : Ω) : (J t ω - J s ω)^2 = (J t ω)^2 - 2 * (J s ω * J t ω) + (J s ω)^2 := by ring
    simp_rw [he]
    rw [integral_add (f := fun x => (J t x)^2-2*(J s x*J t x)) (g := fun x => (J s x)^2)
        (hJt.integrable_sq.sub (hstI.const_mul _)) hJs.integrable_sq,
      integral_sub (f := fun x => (J t x)^2) (g := fun x => 2*(J s x*J t x))
        hJt.integrable_sq (hstI.const_mul _), integral_const_mul,hcov]
    ring

end DufetelleMath.Probability
