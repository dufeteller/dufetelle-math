/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import LSV.Classical.OriginalCalibratedWeakExistence
import LSV.ScalarVarianceReplacement

/-!
# Constant coefficients in the G0 existence theorem

Unit local variance and factor diffusion, with zero factor drift, log variance
and correlation, satisfy the hypotheses of the calibrated weak existence
theorem for every positive horizon and every deterministic initial state.
-/

open MeasureTheory Set Filter
open scoped ContDiff

namespace LSV.Examples

/-- Constant coefficients for which all spatial derivative fields vanish. -/
def constantCoefficients (T : ℝ) : OriginalLSVCoefficientValues where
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
  a_bounds := by simp
  eta_bounds := by norm_num
  rho_bound := by simp
  b_growth := fun _ _ => ⟨0, le_rfl, by simp⟩
  b_one_sided := by simp
  eta_inverse_growth := by
    intro e he
    refine ⟨1, zero_le_one, ?_⟩
    intro t ht y
    simpa using Real.one_le_exp_iff.mpr (mul_nonneg he.le (sq_nonneg y))
  ell_subquadratic := fun e he =>
    ⟨0, le_rfl, fun _ _ _ y => by simpa using mul_nonneg he.le (sq_nonneg y)⟩

private theorem constantWeakScalarDerivative (c : ℝ) :
    HasWeakScalarDerivative (fun _ => c) (fun _ => 0) := by
  have h : deriv (fun _ : ℝ => c) = fun _ => 0 := by
    funext x
    exact deriv_const x c
  rw [← h]
  exact smooth_hasWeakScalarDerivative (fun _ => c) contDiff_const

private theorem zeroWeakDirectionalDerivative (v : ℝ × ℝ) :
    HasWeakDirectionalDerivative (fun _ => 0) (fun _ => 0) v := by
  refine ⟨?_, ?_, ?_⟩
  · exact continuous_const.locallyIntegrable
  · exact continuous_const.locallyIntegrable
  · simp

/-- All source derivatives required in the constant-coefficient case. -/
def constantSourceDerivatives (T : ℝ) :
    (constantCoefficients T).ClassicalSourceDerivatives where
  etaY := fun _ => 0
  ellX := fun _ => 0
  ellY := fun _ => 0
  rhoY := fun _ => 0
  etaY_measurable := measurable_const
  ellX_measurable := measurable_const
  ellY_measurable := measurable_const
  rhoY_measurable := measurable_const
  etaY_growth := fun _ _ => ⟨0, le_rfl, by simp⟩
  ellX_growth := fun _ _ => ⟨0, le_rfl, by simp⟩
  ellY_growth := fun _ _ => ⟨0, le_rfl, by simp⟩
  rhoY_growth := fun _ _ => ⟨0, le_rfl, by simp⟩
  etaY_weak := ae_of_all _ fun _ => constantWeakScalarDerivative 1
  ellX_weak := ae_of_all _ fun _ => zeroWeakDirectionalDerivative (1, 0)
  ellY_weak := ae_of_all _ fun _ => zeroWeakDirectionalDerivative (0, 1)
  rhoY_weak := ae_of_all _ fun _ => zeroWeakDirectionalDerivative (0, 1)

/-- The point-initial terminal applies to these coefficients for every
positive horizon, with both weak derivatives of local variance equal to zero. -/
theorem constant_calibrated_weak_existence (T : ℝ) (hT : 0 < T) (z₀ : ℝ × ℝ) :
    ∃ C : (constantCoefficients T).WholeSpaceDensityCurve hT 1 (by norm_num)
        (⟨Measure.dirac z₀, by infer_instance⟩ : ProbabilityMeasure (ℝ × ℝ)),
      ∃ H : OriginalLSVCoefficientValues.WholeSpaceGeneratorFluxes C,
      ∃ S : C.OriginalSDEPathLaw H, C.CalibratedSDEConclusions H S :=
  (constantCoefficients T).original_calibrated_weak_existence_point hT z₀
    (constantSourceDerivatives T) 0 le_rfl (fun _ => 0) (fun _ => 0)
    measurable_const measurable_const (by simp)
    (ae_of_all _ fun _ => ⟨constantWeakScalarDerivative 1, constantWeakScalarDerivative 0⟩)
    (ae_of_all _ fun _ => continuous_const)

end LSV.Examples
