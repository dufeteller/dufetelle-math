/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Interval.ScalarHypotheses
import LSV.OriginalPeriodicCoefficientAssembly

/-!
# Scalar-only interface to the existing price construction

The existing scalar theorems use a record with additional fields, which
do not appear in the scalar SDE. They are filled by constants solely in
this adapter. None of the physical factor coefficients is replaced when
forming the calibrated generator on the interval.
-/

open MeasureTheory Set
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

variable {d : Model}

def Target.scalarData (H : Target d) : OriginalLSVCoefficientValues where
  T := d.T
  a := d.a
  b := fun _ => 0
  eta := fun _ => 1
  ell := fun _ => 0
  rho := fun _ => 0
  amin := H.amin
  amax := H.amax
  etaMax := 1
  rhoStar := 0
  Cd := 0
  amin_pos := H.amin_pos
  amin_le_amax := H.ordered
  etaMax_pos := zero_lt_one
  rhoStar_nonneg := le_rfl
  rhoStar_lt_one := zero_lt_one
  Cd_nonneg := le_rfl
  a_measurable := d.ma
  b_measurable := measurable_const
  eta_measurable := measurable_const
  ell_measurable := measurable_const
  rho_measurable := measurable_const
  a_bounds := H.bounds
  eta_bounds := fun _ _ _ => ⟨zero_lt_one,le_rfl⟩
  rho_bound := by simp
  b_growth := by
    intro e _
    exact ⟨0,le_rfl,by simp⟩
  b_one_sided := by simp
  eta_inverse_growth := by
    intro e he
    refine ⟨1,zero_le_one,fun _ _ y => ?_⟩
    rw [inv_one,abs_one,one_mul]
    exact Real.one_le_exp_iff.mpr (mul_nonneg he.le (sq_nonneg _))
  ell_subquadratic := by
    intro e he
    refine ⟨0,le_rfl,fun _ _ _ y => ?_⟩
    rw [abs_zero,zero_add]
    exact mul_nonneg he.le (sq_nonneg _)

theorem Potential.Initial.scalar_exp {P : Potential d} {μ : ProbabilityMeasure (ℝ × ℝ)}
    (hμ : P.Initial μ) : Integrable Real.exp (μ.map Prod.fst : Measure ℝ) := by
  rw [ProbabilityMeasure.toMeasure_map]
  exact (integrable_map_measure Real.continuous_exp.aestronglyMeasurable
    measurable_fst.aemeasurable).mpr hμ.2.1

end
end LSV.Interval
