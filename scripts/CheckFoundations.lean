/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.

Author: Romain Dufetelle
https://github.com/dufeteller/dufetelle-math
-/

import Foundations

open Lean Elab Command

-- Check the elaborated import closure before loading the application in the
-- combined verification environment.
run_cmd do
  let modules := (← getEnv).allImportedModuleNames
  let lsv := modules.filter fun moduleName => (`LSV).isPrefixOf moduleName
  unless lsv.isEmpty do
    throwError m!"Foundations imports application modules: {lsv.toList}"
  let foundations := modules.filter fun moduleName => (`Foundations).isPrefixOf moduleName
  logInfo m!"Verified the independent import closure of {foundations.size} foundation modules"

#check LSV.continuousPath_isTight_iff_initial_laws_of_fourth_moment
#check DufetelleMath.MeasureTheory.tendsto_toLp_two_iff_integral_norm_sub_sq
#check LSV.continuous_martingale_square_maximal_of_terminal_memLp
#check LSV.hasLaw_indep_of_restricted_charFun
#check LSV.local_martingale_add_initial_iff
#check LSV.ae_eq_condExp_of_tendsto_L1_condExp
#check LSV.locally_martingale_relativeCompleted_of_indistinguishable
#check LSV.conditional_variance_multiplier_of_integrable
#check LSV.probability_calibrated_ratio_moments_of_integrable_powers
#check LSV.Calibration.flux_L1_tendsto
#check LSV.Calibration.flux_L1_tendsto_nonnegative_marginal
#check LSV.weighted_derivative_of_strong_limit
#check LSV.unbounded_mixed_flux_L1_tendsto_of_strong_L1
#check LSV.Calibration.completedConditionalMoment_condExp_of_pos_on_support
#check LSV.entropy_vitali_of_integrable_power
#check LSV.global_entropy_L1_of_integrable_reference
#check LSV.weak_dissipation_identification_unique
#check LSV.weak_nonnegative_derivative_zero_set
#check LSV.weak_density_root_chain_closed_of_integrable_gradient
#check LSV.weak_product_integrable
#check LSV.weak_quotient_positive_background
#check LSV.weak_marginal_derivative
#check LSV.weak_derivative_convolution_of_smooth_compact
#check LSV.translationTaylorRemainder_L1
#check LSV.lpFunctional_exists_power_density_for_all_tests
