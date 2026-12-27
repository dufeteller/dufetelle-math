/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.OriginalPeriodicCoefficientAssembly

/-!
# Horizon parameter for the classical stochastic integral library

Several path-space definitions in the library are indexed by a record
from which only the horizon is used. The auxiliary constant values
below fill those unused fields. The drift, covariance and filtration
of every stochastic equation are passed separately.
-/

open MeasureTheory Set Real
set_option autoImplicit false
namespace LSV.Interval
noncomputable section

def pathHorizon (T : ℝ) : OriginalLSVCoefficientValues where
  T := T
  a := fun _ => 1
  b := fun _ => 0
  eta := fun _ => 1
  ell := fun _ => 0
  rho := fun _ => 0
  amin := 1
  amax := 1
  etaMax := 1
  rhoStar := 0
  Cd := 0
  amin_pos := zero_lt_one
  amin_le_amax := le_rfl
  etaMax_pos := zero_lt_one
  rhoStar_nonneg := le_rfl
  rhoStar_lt_one := zero_lt_one
  Cd_nonneg := le_rfl
  a_measurable := measurable_const
  b_measurable := measurable_const
  eta_measurable := measurable_const
  ell_measurable := measurable_const
  rho_measurable := measurable_const
  a_bounds := fun _ _ _ => ⟨le_rfl,le_rfl⟩
  eta_bounds := fun _ _ _ => ⟨zero_lt_one,le_rfl⟩
  rho_bound := by simp
  b_growth := fun _ _ => ⟨0,le_rfl,by simp⟩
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

end
end LSV.Interval
