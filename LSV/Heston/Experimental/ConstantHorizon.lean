/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.OriginalPeriodicCoefficientAssembly
import Mathlib.Tactic

/-! An auxiliary constant-coefficient carrier for a prescribed time horizon. It is independent of the Heston–LSV existence proof. -/
open MeasureTheory Set
set_option autoImplicit false
namespace LSV.HestonPreparation

noncomputable def horizonCarrier (T : ℝ) : OriginalLSVCoefficientValues where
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
  amin_pos := by norm_num
  amin_le_amax := le_rfl
  etaMax_pos := by norm_num
  rhoStar_nonneg := le_rfl
  rhoStar_lt_one := by norm_num
  Cd_nonneg := le_rfl
  a_measurable := measurable_const
  b_measurable := measurable_const
  eta_measurable := measurable_const
  ell_measurable := measurable_const
  rho_measurable := measurable_const
  a_bounds := by intros; norm_num
  eta_bounds := by intros; norm_num
  rho_bound := by intros; norm_num
  b_growth := by
    intro e he
    refine ⟨0, le_rfl, ?_⟩
    intro t ht y
    simp
  b_one_sided := by intros; simp
  eta_inverse_growth := by
    intro e he
    refine ⟨1, zero_le_one, ?_⟩
    intro t ht y
    simpa only [inv_one, abs_one, one_mul] using
      Real.one_le_exp_iff.mpr (mul_nonneg he.le (sq_nonneg y))
  ell_subquadratic := by
    intro e he
    refine ⟨0, le_rfl, ?_⟩
    intro t ht x y
    simpa only [abs_zero, zero_add] using mul_nonneg he.le (sq_nonneg y)

@[simp] theorem horizonCarrier_T (T : ℝ) : (horizonCarrier T).T = T := rfl

end LSV.HestonPreparation
