/-
Copyright (c) 2026 Romain Dufetelle.
All rights reserved.

Part of the DufetelleMath library.
https://github.com/dufeteller/dufetelle-math
-/

import DufetelleMath.MathematicalFinance.FluxComparison
import Examples.FluxComparison

open Lean Elab Command

/-! Audit all declarations in the comparison modules, including helpers. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    if let some index := env.getModuleIdxFor? name then
      let moduleName := env.allImportedModuleNames[index.toNat]!
      if (`LSV.Calibration.Comparison).isPrefixOf moduleName || moduleName == `Examples.FluxComparison then
        count := count + 1
        for dependency in ← collectAxioms name do
          unless allowed.contains dependency do
            logError m!"{name} uses an unexpected axiom: {dependency}"
  if count == 0 then
    throwError "No comparison declarations were loaded"
  logInfo m!"Audited the transitive axioms of {count} comparison declarations"

open LSV.Calibration.Comparison

#check @v5_law_flux_stability
#check @v5_law_price_stability
#check @v5_density_flux_stability_tv
#check @calibratedTailDifference_mixed_Icc
#check @conditional_localization_of_exponential_tails
#check @local_density_le_exp_of_rectangle_laws
#check @conditional_weighted_test_gap_le_exp
#check @stationary_excess_eq_zero_iff
#check @ancient_dissipation_rigidity
#check @LSV.Examples.integrated_flux_exp_of_joint_tv
#check @Frequency.tilted_spec
#check @Frequency.tilt_error
#check @Frequency.law_eq_of_tilted_energy
#check @LSV.Examples.cosine_conditional_law_eq
#check @Frequency.law_eq_of_spectral_evolution

#check @Frequency.law_eq_of_signed_pairing
#check @Frequency.forced_pairing
#check @Frequency.mixed_mode_bound

#check @LSV.Calibration.Comparison.symmetric_tail_bound
#check @LSV.Calibration.Comparison.calibratedTailDifference_symmetric

#check @LSV.Calibration.Comparison.oriented_volterra
#check @LSV.Calibration.Comparison.critical_obstruction

#check @LSV.Calibration.Comparison.RankOne.means_and_modes_vanish
#check @LSV.Calibration.Comparison.RankOne.uniform_vanishing
#check @LSV.Calibration.Comparison.RankOne.uniform_det

#check @LSV.Calibration.Comparison.Fredholm.uniform
#check @LSV.Calibration.Comparison.Fredholm.mixture_stability

#check @LSV.Calibration.Comparison.VariableDiffusion.uniform_reserve

#check @LSV.Calibration.Comparison.BoundaryDiffusion.source_loss
#check @LSV.Calibration.Comparison.BoundaryDiffusion.loss_tends_to_zero

#check @LSV.Calibration.Comparison.AffineTail.affine_reserve

#check @LSV.Calibration.Comparison.PowerTail.lower_gain
#check @LSV.Calibration.Comparison.PowerTail.reserve
#check @LSV.Calibration.Comparison.PowerTail.conjugated_density

#check @LSV.Calibration.Comparison.OneSidedTail.zero_limit
#check @LSV.Calibration.Comparison.OneSidedTail.lower_loss
#check @LSV.Calibration.Comparison.OneSidedTail.clipped_potential

#check @LSV.Calibration.Comparison.MomentObstruction.ae_budget
#check @LSV.Calibration.Comparison.MomentObstruction.integrated_factor_cap

#check @LSV.Calibration.Comparison.ThreeLevel.no_common_metric
#check @LSV.Calibration.Comparison.ThreeLevel.chord_pair

#check @LSV.Calibration.Comparison.EntropySplit.signed_split
#check @LSV.Calibration.Comparison.EntropySplit.section_estimate

#check @LSV.Calibration.Comparison.ReferenceMetric.price_reserve
#check @LSV.Calibration.Comparison.ReferenceMetric.averaged_gap
#check @LSV.Calibration.Comparison.ReferenceMetric.derivative_contraction

#check @LSV.Calibration.Comparison.ApproximateReference.split
#check @LSV.Calibration.Comparison.ApproximateReference.perturbation_reserve

#check @LSV.Calibration.Comparison.FactorResolvent.law_shift
#check @LSV.Calibration.Comparison.FactorResolvent.average_bound

#check @LSV.Calibration.Comparison.TransportProxy.transport
#check @LSV.Calibration.Comparison.TransportProxy.normalized_error

#check @LSV.Calibration.Comparison.CriticalProxy.critical_loss
#check @LSV.Calibration.Comparison.CriticalProxy.sixth_moment

#check @LSV.Calibration.Comparison.HeatPotential.potential_estimate
#check @LSV.Calibration.Comparison.HeatPotential.zero_energy

#check @LSV.Calibration.Comparison.PastPotential.causal_estimate
#check @LSV.Calibration.Comparison.PastPotential.entropy_principal

#check @LSV.Calibration.Comparison.ParabolicMetric.identity
#check @LSV.Calibration.Comparison.ParabolicMetric.zero_pair

#check @LSV.Calibration.Comparison.BlowUp.ray_rigidity
#check @LSV.Calibration.Comparison.BlowUp.inverse_pairing
#check @LSV.Calibration.Comparison.BlowUp.tangent_vanishes

#check @LSV.Calibration.Comparison.LevelMetric.mass_sq
#check @LSV.Calibration.Comparison.LevelMetric.cdf_coercivity
#check @LSV.Calibration.Comparison.LevelMetric.absorb_cutoff
#check @LSV.Calibration.Comparison.LogLevel.riccati
#check @LSV.Calibration.Comparison.LogLevel.one_sided_gap
#check @LSV.Calibration.Comparison.LogLevel.transformed_product
#check @LSV.Calibration.Comparison.LogLevel.cut_gap
#check @LSV.Calibration.Comparison.LogLevel.uniform_frequency
#check @LSV.Calibration.Comparison.LevelCorrection.lift_zeros
#check @LSV.Calibration.Comparison.LevelCorrection.lower_moments
#check @LSV.Calibration.Comparison.LevelCorrection.upper_moments
#check @LSV.Calibration.Comparison.LevelCorrection.scaled_determinant
#check @LSV.Calibration.Comparison.LevelCorrection.pole_removal
#check @LSV.Calibration.Comparison.LevelCorrection.determinant_past_half_pi
#check @LSV.Calibration.Comparison.ThreeLevelMetric.outer_vertices
#check @LSV.Calibration.Comparison.ThreeLevelMetric.shear_det
#check @LSV.Calibration.Comparison.ThreeLevelMetric.lower_det
#check @LSV.Calibration.Comparison.ThreeLevelMetric.middle_det
#check @LSV.Calibration.Comparison.ThreeLevelMetric.positive_shear
#check @LSV.Calibration.Comparison.ThreeLevelMetric.choose_scale
#check @LSV.Calibration.Comparison.UnboundedLevel.signed_product
#check @LSV.Calibration.Comparison.UnboundedLevel.inverse_level_gap
#check @LSV.Calibration.Comparison.UnboundedLevel.second_spatial_gap
#check @LSV.Calibration.Comparison.TailCDF.lower_hardy
#check @LSV.Calibration.Comparison.TailCDF.upper_boundary
#check @LSV.Calibration.Comparison.TailCDF.mean_cost
#check @LSV.Calibration.Comparison.TailCDF.absorb_mean
#check @LSV.Calibration.Comparison.TailCDF.split_mean
#check @LSV.Calibration.Comparison.TailCDF.power_hardy
#check @LSV.Calibration.Comparison.TailCDF.truncated_pair
#check @LSV.Calibration.Comparison.TailCDF.cutoff_exponents
#check @LSV.Calibration.Comparison.TailCDF.log_tail_exchange
#check @LSV.Calibration.Comparison.TailCDF.trace_square
#check @LSV.Calibration.Comparison.TailCDF.signed_trace_gap
#check @LSV.Calibration.Comparison.TailCDF.moment_margin
#check @LSV.Calibration.Comparison.PointCumulative.affine_reserve
#check @LSV.Calibration.Comparison.PointCumulative.projection_reserve
#check @LSV.Calibration.Comparison.PointCumulative.kernel_reserve
#check @LSV.Calibration.Comparison.PointCumulative.covariance_gap
#check @LSV.Calibration.Comparison.PointCumulative.absorb
#check @LSV.Calibration.Comparison.RadialComparison.regularized_drift
#check @LSV.Calibration.Comparison.RadialComparison.boundary_gap
#check @LSV.Calibration.Comparison.RadialComparison.radial_reserve
#check @LSV.Calibration.Comparison.RadialComparison.radial_commutator
#check @LSV.Calibration.Comparison.RadialComparison.cutoff_reserve
#check @LSV.Calibration.Comparison.CriticalWeight.price_test
#check @LSV.Calibration.Comparison.CriticalWeight.factor_test
#check @LSV.Calibration.Comparison.CriticalWeight.inward_reserve
#check @LSV.Calibration.Comparison.CriticalWeight.linear_log_pair
#check @LSV.Calibration.Comparison.CriticalWeight.drop_price
#check @LSV.Calibration.Comparison.MovingPriceWeight.separated_mean
#check @LSV.Calibration.Comparison.MovingPriceWeight.cdf_square
#check @LSV.Calibration.Comparison.MovingPriceWeight.near_flux
#check @LSV.Calibration.Comparison.MovingPriceWeight.far_flux
#check @LSV.Calibration.Comparison.MovingPriceWeight.weight_product
#check @LSV.Calibration.Comparison.MovingPriceWeight.absorb_scale
#check @LSV.Calibration.Comparison.MovingCorrelation.root_ratio
#check @LSV.Calibration.Comparison.MovingCorrelation.annulus_gap
#check @LSV.Calibration.Comparison.MovingCorrelation.power_product
#check @LSV.Calibration.Comparison.MovingCorrelation.inward_power
#check @LSV.Calibration.Comparison.MovingCorrelation.mixed_absorption
#check @LSV.Calibration.Comparison.PriceFeedback.resolvent_price
#check @LSV.Calibration.Comparison.PriceFeedback.absorb_error
#check @LSV.Calibration.Comparison.PriceFeedback.finite_range
#check @LSV.Calibration.Comparison.PriceFeedback.annular_transfer
#check @LSV.Calibration.Comparison.ProfilePerturbation.split_secant
#check @LSV.Calibration.Comparison.ProfilePerturbation.tilt_bound
#check @LSV.Calibration.Comparison.ProfilePerturbation.preserve_gap
#check @LSV.Calibration.Comparison.LogCorrelation.derivative_split
#check @LSV.Calibration.Comparison.LogCorrelation.trace_block
#check @LSV.Calibration.Comparison.LogCorrelation.complete_square
#check @LSV.Calibration.Comparison.LogCorrelation.sector_reserve
#check @LSV.Calibration.Comparison.LogCorrelation.strict_gap
#check @LSV.Calibration.Comparison.EulerBoundary.factor_numerator
#check @LSV.Calibration.Comparison.EulerBoundary.factor_margin
#check @LSV.Calibration.Comparison.EulerBoundary.mixed_shift
#check @LSV.Calibration.Comparison.EulerBoundary.shift_cost
#check @LSV.Calibration.Comparison.EulerBoundary.mixed_margin
#check @LSV.Calibration.Comparison.SplitPrice.split_identity
#check @LSV.Calibration.Comparison.SplitPrice.adjoint_square
#check @LSV.Calibration.Comparison.SplitPrice.dual_shift
#check @LSV.Calibration.Comparison.SplitPrice.shifted_cost
#check @LSV.Calibration.Comparison.SplitPrice.choose_loss
#check @LSV.Calibration.Comparison.SplitPrice.annulus_cost
#check @LSV.Calibration.Comparison.SplitPrice.critical_trace
#check @LSV.Calibration.Comparison.SplitPrice.upper_primitive
#check @LSV.Calibration.Comparison.SplitPrice.log_annulus
#check @LSV.Calibration.Comparison.SplitPrice.log_potential_identity
#check @LSV.Calibration.Comparison.SplitPrice.log_potential
#check @LSV.Calibration.Comparison.SplitPrice.log_derivative_cost
#check @LSV.Calibration.Comparison.SplitPrice.log_closure
#check @LSV.Calibration.Comparison.SplitPrice.cutoff_slope
#check @LSV.Calibration.Comparison.SplitPrice.cutoff_resolvent
#check @LSV.Calibration.Comparison.SplitPrice.cutoff_reserve
#check @LSV.Calibration.Comparison.SplitPrice.cutoff_absorb
#check @LSV.Calibration.Comparison.SplitPrice.mixture_flux
#check @LSV.Calibration.Comparison.SplitPrice.mixture_cross
#check @LSV.Calibration.Comparison.SplitPrice.mixture_square
#check @LSV.Calibration.Comparison.SplitPrice.mixture_tail
#check @LSV.Calibration.Comparison.SplitPrice.mixture_reweight
#check @LSV.Calibration.Comparison.SplitPrice.profile_lower
#check @LSV.Calibration.Comparison.SplitPrice.profile_mixed
#check @LSV.Calibration.Comparison.SplitPrice.profile_restart
#check @LSV.Calibration.Comparison.SplitPrice.profile_pressure
#check @LSV.Calibration.Comparison.SplitPrice.profile_margin
#check @LSV.Calibration.Comparison.SplitPrice.feedback_product
#check @LSV.Calibration.Comparison.SplitPrice.level_product
#check @LSV.Calibration.Comparison.SplitPrice.level_shift
#check @LSV.Calibration.Comparison.SplitPrice.noise_commutator
#check @LSV.Calibration.Comparison.SplitPrice.feedback_margin
#check @LSV.Calibration.Comparison.SplitPrice.variable_local
#check @LSV.Calibration.Comparison.SplitPrice.variable_drift
#check @LSV.Calibration.Comparison.SplitPrice.variable_potential
#check @LSV.Calibration.Comparison.SplitPrice.variable_mixed
#check @LSV.Calibration.Comparison.SplitPrice.past_pair
#check @LSV.Calibration.Comparison.SplitPrice.law_pullback
#check @LSV.Calibration.Comparison.SplitPrice.chart_scale
#check @LSV.Calibration.Comparison.SplitPrice.chart_variance
#check @LSV.Calibration.Comparison.SplitPrice.chart_drift
#check @LSV.Calibration.Comparison.SplitPrice.chart_inward
#check @LSV.Calibration.Comparison.PointCumulative.log_slope_square
#check @LSV.Calibration.Comparison.PointCumulative.right_anchor
#check @LSV.Calibration.Comparison.PointCumulative.half_primitive_reserve
#check @LSV.Calibration.Comparison.PointCumulative.cut_reserve
#check @LSV.Calibration.Comparison.PointCumulative.centered_primitive
#check @LSV.Calibration.Comparison.PointCumulative.centered_loss
#check @LSV.Calibration.Comparison.PointCumulative.centered_reserve
#check @LSV.Calibration.Comparison.SplitPrice.atom_normalizer
#check @LSV.Calibration.Comparison.SplitPrice.atom_window
#check @LSV.Calibration.Comparison.SplitPrice.atom_mixture
#check @LSV.Calibration.Comparison.SplitPrice.atom_price_loss
#check @LSV.Calibration.Comparison.SplitPrice.atom_generator
#check @LSV.Calibration.Comparison.SplitPrice.atom_lyapunov
#check @LSV.Calibration.Comparison.BlowUp.entropy_ratio
#check @LSV.Calibration.Comparison.BlowUp.entropy_flux
#check @LSV.Calibration.Comparison.BlowUp.entropy_young
#check @LSV.Calibration.Comparison.BlowUp.gaussian_reserve
#check @LSV.Calibration.Comparison.BlowUp.frozen_secant
#check @LSV.Calibration.Comparison.BlowUp.frozen_residual
#check @LSV.Calibration.Comparison.BlowUp.frozen_pair
#check @LSV.Calibration.Comparison.BlowUp.frozen_improvement
#check @LSV.Calibration.Comparison.BlowUp.frozen_flat
#check @LSV.Calibration.Comparison.BlowUp.cdf_defect
#check @LSV.Calibration.Comparison.BlowUp.common_mean_tilt
#check @LSV.Calibration.Comparison.BlowUp.shift_average
#check @LSV.Calibration.Comparison.BlowUp.cdf_square_error
#check @LSV.Calibration.Comparison.BlowUp.inverse_level_remainder
#check @LSV.Calibration.Comparison.BlowUp.inverse_level_average
#check @LSV.Calibration.Comparison.BlowUp.inverse_level_support
#check @LSV.Calibration.Comparison.BlowUp.inverse_level_cube
#check @LSV.Calibration.Comparison.BlowUp.cell_covariance
#check @LSV.Calibration.Comparison.BlowUp.partition_covariance
#check @LSV.Calibration.Comparison.BlowUp.partition_square
#check @LSV.Calibration.Comparison.BlowUp.cell_variance_zero
#check @LSV.Calibration.Comparison.BlowUp.wing_square
#check @LSV.Calibration.Comparison.BlowUp.wing_collapse
#check @LSV.Calibration.Comparison.BlowUp.wing_normalize
#check @LSV.Calibration.Comparison.BlowUp.wing_interval_lower
#check @LSV.Calibration.Comparison.BlowUp.wing_interval_upper
#check @LSV.Calibration.Comparison.BlowUp.wing_strip
#check @LSV.Calibration.Comparison.BlowUp.wing_time_ratio
#check @LSV.Calibration.Comparison.BlowUp.wing_affine_slope
#check @LSV.Calibration.Comparison.BlowUp.level_dispersion
#check @LSV.Calibration.Comparison.BlowUp.level_dual
#check @LSV.Calibration.Comparison.BlowUp.level_shift_bound
#check @LSV.Calibration.Comparison.BlowUp.level_blend
#check @LSV.Calibration.Comparison.BlowUp.center_sign
#check @LSV.Calibration.Comparison.BlowUp.center_rigidity
#check @LSV.Calibration.Comparison.BlowUp.center_moment
#check @LSV.Calibration.Comparison.BlowUp.center_cutoff
#check @LSV.Calibration.Comparison.BlowUp.forward_entropy_point
#check @LSV.Calibration.Comparison.BlowUp.forward_entropy_cancel
#check @LSV.Calibration.Comparison.BlowUp.forward_perspective
#check @LSV.Calibration.Comparison.BlowUp.forward_normalize
#check @LSV.Calibration.Comparison.BlowUp.current_reserve
#check @LSV.Calibration.Comparison.BlowUp.current_dual
#check @LSV.Calibration.Comparison.BlowUp.current_dual_eq
#check @LSV.Calibration.Comparison.BlowUp.scalar_commutator
#check @LSV.Calibration.Comparison.BlowUp.score_center
#check @LSV.Calibration.Comparison.BlowUp.score_mean
#check @LSV.Calibration.Comparison.BlowUp.score_gap
#check @LSV.Calibration.Comparison.BlowUp.score_scaling
#check @LSV.Calibration.Comparison.BlowUp.tilted_factor_generator
#check @LSV.Calibration.Comparison.BlowUp.tilted_price_production
#check @LSV.Calibration.Comparison.BlowUp.tilted_price_absorb
#check @LSV.Calibration.Comparison.BlowUp.proxy_price_split
#check @LSV.Calibration.Comparison.BlowUp.proxy_factor_split
#check @LSV.Calibration.Comparison.BlowUp.proxy_velocity_bound
#check @LSV.Calibration.Comparison.BlowUp.cell_hellinger_variation
#check @LSV.Calibration.Comparison.BlowUp.cell_current_young
#check @LSV.Calibration.Comparison.BlowUp.cell_pulse_cost
#check @LSV.Calibration.Comparison.BlowUp.mixed_common_flux
#check @LSV.Calibration.Comparison.BlowUp.mixed_half_restore
#check @LSV.Calibration.Comparison.BlowUp.mixed_half_mean
#check @LSV.Calibration.Comparison.BlowUp.mixed_current_gap
#check @LSV.Calibration.Comparison.BlowUp.trace_fourier_square
#check @LSV.Calibration.Comparison.BlowUp.trace_fourier_nonneg
#check @LSV.Calibration.Comparison.BlowUp.trace_covariance_limit
#check @LSV.Calibration.Comparison.BlowUp.orthogonal_price_bound
#check @LSV.Calibration.Comparison.BlowUp.orthogonal_factor_square
#check @LSV.Calibration.Comparison.BlowUp.orthogonal_flux_cost
#check @LSV.Calibration.Comparison.BlowUp.orthogonal_mean_derivative
#check @LSV.Calibration.Comparison.BlowUp.signed_mixed_integral
#check @LSV.Calibration.Comparison.BlowUp.signed_mixed_coefficient
#check @LSV.Calibration.Comparison.BlowUp.signed_mixed_center
#check @LSV.Calibration.Comparison.BlowUp.signed_marginal_center
#check @LSV.Calibration.Comparison.BlowUp.signed_mixed_absorb
#check @LSV.Calibration.Comparison.BlowUp.reference_transfer
#check @LSV.Calibration.Comparison.BlowUp.reference_product_large
#check @LSV.Calibration.Comparison.BlowUp.reference_exp_tangent
#check @LSV.Calibration.Comparison.BlowUp.reference_exp_average
#check @LSV.Calibration.Comparison.BlowUp.score_log_shift
#check @LSV.Calibration.Comparison.BlowUp.score_large_gradient
#check @LSV.Calibration.Comparison.BlowUp.score_anchor_growth
#check @LSV.Calibration.Comparison.BlowUp.score_density_lower
#check @LSV.Calibration.Comparison.BlowUp.conditional_tail_excess
#check @LSV.Calibration.Comparison.BlowUp.conditional_tail_slope
#check @LSV.Calibration.Comparison.BlowUp.conditional_tail_recenter
#check @LSV.Calibration.Comparison.BlowUp.conditional_slab_product
#check @LSV.Calibration.Comparison.BlowUp.two_growth_reciprocal
#check @LSV.Calibration.Comparison.BlowUp.two_growth_weight
#check @LSV.Calibration.Comparison.BlowUp.two_growth_contradiction
#check @LSV.Calibration.Comparison.BlowUp.variance_hellinger_transfer
#check @LSV.Calibration.Comparison.BlowUp.variance_fixed_tilt
#check @LSV.Calibration.Comparison.BlowUp.variance_log_gap
#check @LSV.Calibration.Comparison.BlowUp.wing_cutoff_gap
#check @LSV.Calibration.Comparison.BlowUp.wing_entropy_trim
#check @LSV.Calibration.Comparison.BlowUp.wing_moment_trim
#check @LSV.Calibration.Comparison.BlowUp.wing_subsequence_conflict
#check @LSV.Calibration.Comparison.BlowUp.wing_tilt_variance
#check @LSV.Calibration.Comparison.BlowUp.wing_moment_balance
#check @LSV.Calibration.Comparison.BlowUp.wing_score_variance
#check @LSV.Calibration.Comparison.BlowUp.wing_interval_mass
#check @LSV.Calibration.Comparison.BlowUp.wing_gaussian_drop
#check @LSV.Calibration.Comparison.BlowUp.wing_block_slope
#check @LSV.Calibration.Comparison.BlowUp.wing_block_max
#check @LSV.Calibration.Comparison.BlowUp.price_tail_half
#check @LSV.Calibration.Comparison.BlowUp.price_tail_iterate
#check @LSV.Calibration.Comparison.BlowUp.price_tail_blocks
#check @LSV.Calibration.Comparison.BlowUp.price_tail_radius_cost
#check @LSV.Calibration.Comparison.BlowUp.local_rise_absorb
#check @LSV.Calibration.Comparison.BlowUp.local_rise_persist
#check @LSV.Calibration.Comparison.BlowUp.local_rise_forced
#check @LSV.Calibration.Comparison.BlowUp.local_rise_duration
#check @LSV.Calibration.Comparison.BlowUp.excess_clock_ratio
#check @LSV.Calibration.Comparison.BlowUp.excess_clock_length
#check @LSV.Calibration.Comparison.BlowUp.excess_clock_persist
#check @LSV.Calibration.Comparison.BlowUp.excess_clock_transfer
#check @LSV.Calibration.Comparison.BlowUp.excess_average_cost
#check @LSV.Calibration.Comparison.BlowUp.excess_coordinate_step
#check @LSV.Calibration.Comparison.BlowUp.excess_mesh_gap
#check @LSV.Calibration.Comparison.BlowUp.linear_clock_smoothing
#check @LSV.Calibration.Comparison.BlowUp.linear_clock_tilt
#check @LSV.Calibration.Comparison.BlowUp.linear_clock_speed
#check @LSV.Calibration.Comparison.BlowUp.linear_clock_one_sided
#check @LSV.Calibration.Comparison.BlowUp.wing_tilt_generator
#check @LSV.Calibration.Comparison.BlowUp.wing_tilt_gaussian
#check @LSV.Calibration.Comparison.BlowUp.wing_tilt_integrated
#check @LSV.Calibration.Comparison.BlowUp.wing_spike_fraction
#check @LSV.Calibration.Comparison.BlowUp.target_tilt_split
#check @LSV.Calibration.Comparison.BlowUp.target_tilt_absorb
#check @LSV.Calibration.Comparison.BlowUp.target_tilt_average
#check @LSV.Calibration.Comparison.BlowUp.bump_slope_bounds
#check @LSV.Calibration.Comparison.BlowUp.bump_gap_center
#check @LSV.Calibration.Comparison.BlowUp.bump_gap_near
#check @LSV.Calibration.Comparison.BlowUp.affine_tilt_gap
#check @LSV.Calibration.Comparison.BlowUp.tilt_translate_bound
#check @LSV.Calibration.Comparison.BlowUp.tilt_translate_mass
#check @LSV.Calibration.Comparison.BlowUp.gaussian_window_shift
#check @LSV.Calibration.Comparison.BlowUp.gaussian_window_drift
#check @LSV.Calibration.Comparison.BlowUp.gaussian_window_variance
#check @LSV.Calibration.Comparison.BlowUp.gaussian_window_hazard
#check @LSV.Calibration.Comparison.BlowUp.gaussian_window_cost
#check @LSV.Calibration.Comparison.BlowUp.hazard_entropy_flux
#check @LSV.Calibration.Comparison.BlowUp.hazard_transport_bound
#check @LSV.Calibration.Comparison.BlowUp.hazard_inverse_difference
#check @LSV.Calibration.Comparison.BlowUp.hazard_window_square
#check @LSV.Calibration.Comparison.BlowUp.hazard_test_transfer
#check @LSV.Calibration.Comparison.BlowUp.reciprocal_tail_split
#check @LSV.Calibration.Comparison.BlowUp.reciprocal_tail_outflow
#check @LSV.Calibration.Comparison.BlowUp.reciprocal_tail_young
#check @LSV.Calibration.Comparison.BlowUp.reciprocal_tail_remove
#check @LSV.Calibration.Comparison.BlowUp.reciprocal_tail_integral
#check @LSV.Calibration.Comparison.BlowUp.flat_residual_order
#check @LSV.Calibration.Comparison.BlowUp.cube_difference_lower
#check @LSV.Calibration.Comparison.BlowUp.flat_fourth_ordered
#check @LSV.Calibration.Comparison.BlowUp.flat_fourth
#check @LSV.Calibration.Comparison.BlowUp.flat_fourth_integral
#check @LSV.Calibration.Comparison.BlowUp.hazard_cubic_sign
#check @LSV.Calibration.Comparison.BlowUp.peak_weighted_split
#check @LSV.Calibration.Comparison.BlowUp.peak_recenter
#check @LSV.Calibration.Comparison.BlowUp.peak_weighted_persist
#check @LSV.Calibration.Comparison.BlowUp.peak_test_rise
#check @LSV.Calibration.Comparison.BlowUp.peak_duration_bound
#check @LSV.Calibration.Comparison.BlowUp.ray_time_scale
#check @LSV.Calibration.Comparison.BlowUp.ray_detect_rise
#check @LSV.Calibration.Comparison.BlowUp.ray_finite_detection
#check @LSV.Calibration.Comparison.BlowUp.ray_drop_coupling
#check @LSV.Calibration.Comparison.BlowUp.ray_reset_step
#check @LSV.Calibration.Comparison.BlowUp.ray_excess_step
#check @LSV.Calibration.Comparison.BlowUp.ray_negative_cost
#check @LSV.Calibration.Comparison.BlowUp.ray_count_cancel
#check @LSV.Calibration.Comparison.BlowUp.ray_increment_proxy
#check @LSV.Calibration.Comparison.BlowUp.ray_offset_cancel
#check @LSV.Calibration.Comparison.BlowUp.ray_increment_budget
#check @LSV.Calibration.Comparison.BlowUp.local_score_transfer
#check @LSV.Calibration.Comparison.BlowUp.local_log_absorb
#check @LSV.Calibration.Comparison.BlowUp.shell_barrier_slope
#check @LSV.Calibration.Comparison.BlowUp.shell_no_crossing
#check @LSV.Calibration.Comparison.BlowUp.shell_log_drift
#check @LSV.Calibration.Comparison.BlowUp.shell_dyadic_charge
#check @LSV.Calibration.Comparison.BlowUp.shell_dyadic_no_cross
#check @LSV.Calibration.Comparison.BlowUp.shell_flat_interval
#check @LSV.Calibration.Comparison.BlowUp.hazard_local_upper
#check @LSV.Calibration.Comparison.BlowUp.hazard_cube_split
#check @LSV.Calibration.Comparison.BlowUp.hazard_mixed_square
#check @LSV.Calibration.Comparison.BlowUp.hazard_variance_absorb
#check @LSV.Calibration.Comparison.BlowUp.peak_fixed_center
#check @LSV.Calibration.Comparison.BlowUp.peak_recenter_loss
#check @LSV.Calibration.Comparison.BlowUp.peak_net_rise
#check @LSV.Calibration.Comparison.BlowUp.narrow_peak_count
#check @LSV.Calibration.Comparison.BlowUp.excess_corrected_derivative
#check @LSV.Calibration.Comparison.BlowUp.excess_ratio_clock
#check @LSV.Calibration.Comparison.BlowUp.excess_linear_budget
#check @LSV.Calibration.Comparison.BlowUp.corrected_narrow_count
#check @LSV.Calibration.Comparison.BlowUp.outward_product_cancel
#check @LSV.Calibration.Comparison.BlowUp.outward_one_sided
#check @LSV.Calibration.Comparison.BlowUp.outward_overshoot
#check @LSV.Calibration.Comparison.BlowUp.inward_upper_tangent
#check @LSV.Calibration.Comparison.BlowUp.outward_first_order
#check @LSV.Calibration.Comparison.BlowUp.outward_time_square
#check @LSV.Calibration.Comparison.BlowUp.outward_score_square
#check @LSV.Calibration.Comparison.BlowUp.forecast_split
#check @LSV.Calibration.Comparison.BlowUp.forecast_upper
#check @LSV.Calibration.Comparison.BlowUp.forecast_scale
#check @LSV.Calibration.Comparison.BlowUp.forecast_contradiction
#check @LSV.Calibration.Comparison.BlowUp.forecast_directed_covariance
#check @LSV.Calibration.Comparison.BlowUp.forecast_flank_trap
#check @LSV.Calibration.Comparison.BlowUp.forecast_flank_variance
#check @LSV.Calibration.Comparison.BlowUp.forecast_tilted_bound
