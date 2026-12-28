# Scientific catalogue

These entries cover major formal results and reusable tools. Their permanent
IDs identify results independently of Lean names and module locations.
The [registry](registry.json) supplies the editorial descriptions.
Lean supplies the precise types, axiom sets and dependencies.

Levels A and B designate major results and reusable tools. The compiled
index also covers structural and technical declarations.

[Local lookup and certified signatures](../AI/README.md) ·
[Proof strategies](../AI/PROOF_STRATEGIES.md) · [Limits](../AI/LIMITATIONS.md)

- [Analysis](#analysis)
- [Measure theory](#measure-theory)
- [Probability](#probability)
- [Stochastic calculus](#stochastic-calculus)
- [Stochastic differential equations](#stochastic-differential-equations)
- [Partial differential equations](#partial-differential-equations)
- [Numerical analysis](#numerical-analysis)
- [Mathematical finance](#mathematical-finance)
- [Finance](#finance)
- [Calibration](#calibration)

## Analysis

### An explicit L² stability obstruction for the half-Hardy operator

`dfm.analysis.half-hardy-l2-obstruction` · Level A · Certified

**Hypotheses.** Use the constant-weight time average on the unit interval and the square-integrable test functions t to the power −1/2+epsilon, with epsilon positive.

**Conclusion.** There is no positive lower L² stability constant for the identity minus one half of the Hardy average on these tests.

**Formal proof.** Integrate each power explicitly and compute its attenuation factor epsilon divided by 1/2+epsilon. Squaring and taking epsilon arbitrarily small excludes a positive uniform lower bound.

**Scope.** The explicit family uses unrestricted L² test functions. A bounded truncation argument is a separate step.

Lean declaration `DufetelleMath.Analysis.not_exists_halfHardy_L2_lower_bound`
after `import Foundations.Analysis.HardyThresholdObstruction`. [Lean source](../Foundations/Analysis/HardyThresholdObstruction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic branch for a source cut to a short initial interval

`dfm.analysis.analytic-forced-branch-initial-cutoff` · Level A · Certified

**Hypotheses.** Let the first two source derivatives have the sum-norm bounds and let the reference state derivative have a bounded inverse. Take a continuous Bochner source on a positive auxiliary interval.

**Conclusion.** A single positive cutoff length works for every datum in the reduced data radius. The solutions of the forced centered equation form a real analytic branch on its interior.

**Formal proof.** Choose the cutoff to meet the quarter-radius forcing budget. The solution certificate yields continuity, and the same state derivative bound gives the analytic implicit function at each interior datum.

**Scope.** The branch is constructed in the graph of the auxiliary interval. A separate identity identifies the unforced rate on the initial interval when the continuous source represents the reference spatial source.

Lean declaration `DufetelleMath.Analysis.exists_analytic_centeredSourceResidual_initial_cutoff`
after `import Foundations.Analysis.ShortTimeSource`. [Lean source](../Foundations/Analysis/ShortTimeSource.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic branch for a source on the sum-norm product

`dfm.analysis.analytic-source-branch-sum-norm-radii` · Level A · Certified

**Hypotheses.** Take an analytic source on a ball in the sum norm on state and data, with three derivative bounds on the half-ball and an inverse bound for the reference state derivative.

**Conclusion.** The centered residual has a unique zero in the specified state ball for each datum in the closed data ball. The branch is analytic on the interior, obeys the three derivative bounds of equation (5), and carries a residual error certificate.

**Formal proof.** Apply the mean value inequality to the source and its first derivative to obtain the residual contraction. Use the implicit function theorem at branch points and differentiate in the sum-norm directions.

**Scope.** The source and the reference inverse bounds are abstract hypotheses.

Lean declaration `DufetelleMath.Analysis.exists_analytic_centeredSourceResidual_branch`
after `import Foundations.Analysis.PreconditionedSourceBranch`. [Lean source](../Foundations/Analysis/PreconditionedSourceBranch.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic propagation with a finite sequence of marks

`dfm.analysis.analytic-marked-linear-propagation` · Level A · Certified

**Hypotheses.** Use a finite sequence of analytic families of bounded trace operators, fixed bounded marking operators, and an analytic initial state.

**Conclusion.** The final bounded linear observation of the successively propagated and marked state is analytic.

**Formal proof.** Correcting an initial lift by the zero-trace inverse constructs an analytic trace propagator at invertible parameters. Compose the propagation and marking maps by induction over the list of dates.

**Scope.** The result applies to finitely many dates. The connection to a stochastic path expectation uses the particular model and its Markov property.

Lean declaration `DufetelleMath.Analysis.analyticOnNhd_markedLinearPropagation`
after `import Foundations.Analysis.AnalyticMarkedPropagation`. [Lean source](../Foundations/Analysis/AnalyticMarkedPropagation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic residual branch with its first derivative bound

`dfm.analysis.preconditioned-analytic-branch-first-bound` · Level A · Certified

**Hypotheses.** Take a local zero branch of an analytic residual with the preconditioned residual bound of equation (4), a preconditioned state derivative within one half of the identity, and a bound H1 on the data derivative.

**Conclusion.** The branch is analytic at the datum and its first derivative has norm at most 2BH1.

**Formal proof.** The residual estimate gives continuity. A Neumann inverse and the half-identity bound control the state inverse. The analytic implicit function agrees locally with the continuous branch and gives its derivative.

**Scope.** The result is stated for abstract Banach spaces with a local zero branch.

Lean declaration `DufetelleMath.Analysis.analyticAt_and_norm_fderiv_preconditioned_branch`
after `import Foundations.Analysis.PreconditionedResidualRadii`. [Lean source](../Foundations/Analysis/PreconditionedResidualRadii.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic terminal payoff and its derivative by transposition

`dfm.analysis.analytic-terminal-payoff-adjoint-derivative` · Level A · Certified

**Hypotheses.** Use an analytic solution branch of an analytic residual with invertible state derivative, and take a bounded linear terminal trace and payoff.

**Conclusion.** The terminal price is analytic and its derivative on each direction is the adjoint applied to the direct source variation.

**Formal proof.** Differentiate the residual on the branch by the implicit function theorem. Compose with the terminal trace and use the transpose of the state inverse.

**Scope.** The result uses bounded linear observations and the invertible state derivative at the evaluation point.

Lean declaration `DufetelleMath.Analysis.analytic_terminalPayoff_and_fderiv_of_branch`
after `import Foundations.Analysis.AnalyticTerminalPayoff`. [Lean source](../Foundations/Analysis/AnalyticTerminalPayoff.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Bochner convergence in a closed finite product subspace

`dfm.analysis.bochner-closed-subspace-coordinate-limit` · Level A · Certified

**Hypotheses.** The field values belong to a complete linear subspace of a finite product of real normed spaces. Every component converges strongly in Bochner L² along a nontrivial filter.

**Conclusion.** The limiting components assemble to a field valued in the same subspace, and there is strong convergence in its original Bochner norm.

**Formal proof.** The sum of the component norms controls the Bochner product norm. Assemble the limiting coordinates and use the closed range of the isometric inclusion of the complete subspace.

**Scope.** The theorem uses a finite family of coordinates and strong convergence.

Lean declaration `DufetelleMath.Analysis.exists_bochnerPiSubmodule_of_tendsto_coordinates`
after `import Foundations.Analysis.BochnerFiniteProduct`. [Lean source](../Foundations/Analysis/BochnerFiniteProduct.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Cauchy operator bounds for iterated Fréchet derivatives on a half-ball

`dfm.analysis.complex-ball-cauchy-operator-bounds` · Level A · Certified

**Hypotheses.** A map between complex normed spaces is analytic and bounded by M on an open ball of radius R > 0.

**Conclusion.** For every positive order j, the operator norm of the j-th Fréchet derivative is at most (2j/R)^j M throughout the closed half-ball.

**Formal proof.** Apply the first derivative estimate on affine complex lines to each successive Fréchet derivative. Divide the available radius equally among the derivatives and take the limit of smaller radii.

**Scope.** The operator norm uses the given norms of the complex spaces.

Lean declaration `DufetelleMath.Analysis.norm_iteratedFDeriv_le_of_complexBall`
after `import Foundations.Analysis.ComplexCauchyBounds`. [Lean source](../Foundations/Analysis/ComplexCauchyBounds.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Compactly supported all-order time jets for one positive leverage

`dfm.analysis.parametric-borel-log-leverage` · Level A · Certified

**Hypotheses.** A sequence of smooth spatial jets vanishes outside one compact set.

**Conclusion.** One smooth uniformly positive and bounded leverage has the given time derivatives of the logarithm of its square at the initial slice. It is one off the compact band and all derivatives of its difference from one are bounded.

**Formal proof.** Scale each cutoff monomial in time so that its partial derivatives through half its degree have a geometric bound. Sum in the smooth topology, evaluate the time derivatives at zero, and exponentiate half the extension.

**Scope.** The jets are given as data. Their identification with the physical conditional moment dynamics needs the separate all-order stochastic remainder argument.

Lean declaration `DufetelleMath.Analysis.exists_smooth_positive_leverage_of_logTimeJets`
after `import Foundations.Analysis.ParametricBorelExtension`. [Lean source](../Foundations/Analysis/ParametricBorelExtension.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Conjugacy and norm of the change in a transposed terminal trace

`dfm.analysis.terminal-adjoint-operator-perturbation` · Level A · Certified

**Hypotheses.** Use two invertible bounded generators with the same bounded trace and possibly different terminal payoffs.

**Conclusion.** The change of the source adjoint is bounded by the changes in the terminal payoff and the generator, multiplied by the norm of the reference inverse.

**Formal proof.** Use the exact transposition perturbation identity on the inverse image of an arbitrary source and bound each of its two terms in operator norm.

**Scope.** The operator bound uses the given norms of the trace, inverse and translated adjoint.

Lean declaration `DufetelleMath.Analysis.norm_terminalTraceTransposition_sub_le`
after `import Foundations.Analysis.TerminalTraceTransposition`. [Lean source](../Foundations/Analysis/TerminalTraceTransposition.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Density of uniform step rates in Bochner L²

`dfm.analysis.uniform-time-step-rate-density` · Level A · Certified

**Hypotheses.** The measure is Lebesgue restricted to a finite time interval. The prescribed rate is Bochner L² in a real normed space.

**Conclusion.** For each positive error tolerance and every sufficiently fine uniform time mesh, some piecewise constant rate lies within the tolerance in the L² norm.

**Formal proof.** Bounded continuous rates are dense in Bochner L². Uniform continuity on the closed time interval controls the error of sampling at the left endpoint of each cell.

**Scope.** The density theorem uses the L² norm. Quantitative first-order bounds are available under the time regularity hypotheses of the associated interpolation estimates.

Lean declaration `DufetelleMath.Analysis.eventually_exists_timeMeshStepRate_dist_lt`
after `import Foundations.Analysis.TimeMeshApproximation`. [Lean source](../Foundations/Analysis/TimeMeshApproximation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Effective local inverse with a Lipschitz derivative

`dfm.analysis.preconditioned-local-inverse-lipschitz-derivative` · Level A · Certified

**Hypotheses.** On the closed parameter ball of radius r, the forward derivative has Lipschitz constant H and its preconditioned distance to the identity is at most one half. The reference inverse norm is at most L.

**Conclusion.** The forward map has a local inverse for shocks of norm less than r/(2L), with parameter norm at most 2L times the shock norm. The inverse has a differential with Lipschitz constant at most 8L³H on this market ball.

**Formal proof.** Solve each market equation by the preconditioned residual contraction. The contraction estimate also bounds differences between the solutions. Invert each nearby derivative by a Neumann estimate, then subtract the inverse derivatives by the resolvent identity.

**Scope.** The derivative and its uniform bounds are input data for the theorem.

Lean declaration `DufetelleMath.Analysis.exists_preconditioned_inverse_C11`
after `import Foundations.Analysis.LipschitzInverseDerivative`. [Lean source](../Foundations/Analysis/LipschitzInverseDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Effective preconditioned inverse with a dual price Taylor bound

`dfm.analysis.preconditioned-dual-taylor-inverse` · Level A · Certified

**Hypotheses.** The center derivative is invertible, the quote derivative has a controlled linear modulus on the ball, and the payoff has a quadratic Taylor estimate. The shock norm is at most the specified radius divided by twice the inverse norm bound.

**Conclusion.** There is a unique calibrated parameter in the ball, with norm at most twice the inverse norm bound times the shock norm. The adjoint gives the explicit second-order remainder in Theorem 24.1.

**Formal proof.** Apply the preconditioned residual contraction with factor one half. Integrate the derivative estimate on each radius of the ball. Eliminate the linear parameter term by the dual inverse equation, then combine the quote and payoff Taylor estimates.

**Scope.** The result supplies the local root and the price remainder given the derivative bounds. It applies to Banach spaces as well as finite quote vectors.

Lean declaration `DufetelleMath.Analysis.exists_finite_smile_calibration_with_dual_remainder`
after `import Foundations.Analysis.PreconditionedTaylorInverse`. [Lean source](../Foundations/Analysis/PreconditionedTaylorInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact factorial Taylor bounds on a Banach-space segment

`dfm.analysis.analytic-branch-taylor-segment-remainders` · Level A · Certified

**Hypotheses.** Let the segment lie in an open analytic domain and bound the second and third Fréchet derivatives by U₂ and U₃.

**Conclusion.** The first Taylor remainder has norm at most U₂ times the squared increment norm divided by 2. The second has norm at most U₃ times the cubed increment norm divided by 6.

**Formal proof.** Compose along the affine segment and apply the one-dimensional integral remainder. Bound the evaluated multilinear derivative by its operator norm and integrate the nonnegative Taylor weight.

**Scope.** The segment and both endpoints must lie in the open domain where the derivative bounds hold.

Lean declaration `DufetelleMath.Analysis.analyticOnNhd_taylor_segment_remainders`
after `import Foundations.Analysis.TaylorSegmentRemainder`. [Lean source](../Foundations/Analysis/TaylorSegmentRemainder.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit contraction radii for a centered residual with additive forcing

`dfm.analysis.centered-residual-forced-radii` · Level A · Certified

**Hypotheses.** Assume the first two source derivative bounds in the combined norm and a bound B for the reference state inverse. The source perturbation obeys the quarter-radius budget and the data norm obeys the reduced radius.

**Conclusion.** The centered nonlinear residual reaches the prescribed forcing at a unique state in the original closed state ball, with the same a posteriori estimate for the forced residual.

**Formal proof.** Subtract the forcing from the residual and bound its preconditioned displacement at zero by the sum of the data and forcing budgets. The forcing leaves the state derivative of the iteration unchanged.

**Scope.** This theorem concerns the forced residual on the auxiliary interval.

Lean declaration `DufetelleMath.Analysis.exists_zero_of_centeredSourceResidual_forced_radii`
after `import Foundations.Analysis.PreconditionedSourceBranch`. [Lean source](../Foundations/Analysis/PreconditionedSourceBranch.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exponential resolvent bound for a bounded Volterra kernel on L-infinity

`dfm.analysis.bounded-volterra-finite-horizon-resolvent` · Level A · Certified

**Hypotheses.** The measurable kernel has an absolute bound on the chronological triangle of a finite nonnegative time horizon.

**Conclusion.** The identity plus the kernel operator on bounded time classes has a two-sided inverse with norm bounded by the exponential of the kernel bound times the horizon.

**Formal proof.** Build the operator on almost-everywhere classes using Fubini and the measurable integral. Integrate the previous power bound on each maturity prefix to obtain the factorial. Sum the alternating powers in operator norm.

**Scope.** The resolvent acts on L-infinity of the finite horizon.

Lean declaration `DufetelleMath.Analysis.BoundedVolterraKernel.exists_resolvent`
after `import Foundations.Analysis.BoundedVolterraOperator`. [Lean source](../Foundations/Analysis/BoundedVolterraOperator.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Finite ordered-integral budget for moment propagation

`dfm.analysis.finite-moment-picard-budget` · Level A · Certified

**Hypotheses.** The exact moment vector satisfies its Volterra equation and has a uniform rowwise budget. The operator coefficients are continuous and bounded on the unit time interval.

**Conclusion.** Every finite Picard iterate has a componentwise error of order t to the power of the iteration depth with the stated recursive row budget.

**Formal proof.** Use the Volterra equation and integrate the current rowwise bound in time.

**Scope.** The actual moment bounds are inputs. A convergent infinite series of moments is unnecessary.

Lean declaration `DufetelleMath.Analysis.norm_moment_sub_picard_le`
after `import Foundations.Analysis.MomentPicardBudget`. [Lean source](../Foundations/Analysis/MomentPicardBudget.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Fourth-order bias for a Richardson centered difference

`dfm.analysis.richardson-centered-analytic-bias` · Level A · Certified

**Hypotheses.** A complex function is represented by a convergent power series with the supplied Cauchy coefficient budget. Both centered steps lie inside the series disk.

**Conclusion.** The Richardson combination cancels the leading bias and satisfies the explicit fourth-order geometric tail bound.

**Formal proof.** Pair even and odd series indices, separate the linear and cubic terms, and sum the remaining geometric envelopes.

**Scope.** The result concerns the analytic bias. Point-evaluation and arithmetic errors are additional numerical budgets.

Lean declaration `DufetelleMath.Analysis.norm_richardson_centered_powerSeries_le`
after `import Foundations.Analysis.RichardsonPowerSeries`. [Lean source](../Foundations/Analysis/RichardsonPowerSeries.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Geometric Fourier tail in two independent increment frequencies

`dfm.analysis.two-fixing-increment-fourier-tail` · Level A · Certified

**Hypotheses.** The nonnegative envelope of the two-cell coefficients is a product of two symmetric geometric profiles.

**Conclusion.** The tail outside the increment-frequency square of radius N is bounded by 8 C² times (1+q) q^(N+1) divided by (1-q)².

**Formal proof.** Sum both signed one-dimensional tails exactly and bound the complement of the square by the sum of its two strips.

**Scope.** The cutoff uses frequencies (n+m,m). A companion result bounds a square in fixing coordinates at twice the radius.

Lean declaration `DufetelleMath.Analysis.tsum_twoFixing_increment_geometric_tail`
after `import Foundations.Analysis.FourierIncrementTail`. [Lean source](../Foundations/Analysis/FourierIncrementTail.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Global value and rate bounds for Bochner time interpolation

`dfm.analysis.uniform-bochner-time-interpolation-error` · Level A · Certified

**Hypotheses.** The uniform mesh has n+1 steps on a finite nonnegative time horizon, and the input rate is Bochner square integrable in a real Hilbert space.

**Conclusion.** The affine interpolant of the primitive and the cell-average approximation of a primitive rate have squared L2 errors at most the squared mesh width times the squared L2 norm of the supplied rate or rate derivative, respectively.

**Formal proof.** Cell averages preserve every nodal primitive integral. Apply the cell estimate to each cell and sum the squared errors on the disjoint cells.

**Scope.** The time estimate concerns the continuous Bochner norm. Combining it with the spatial Fourier projection is a separate approximation result.

Lean declaration `DufetelleMath.Analysis.integral_uniformTimeMesh_error_sq_le`
after `import Foundations.Analysis.TimeMeshInterpolation`. [Lean source](../Foundations/Analysis/TimeMeshInterpolation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Hardy average in the singular price-measure pivot

`dfm.analysis.weighted-hardy-price-pivot` · Level A · Certified

**Hypotheses.** The input is a nonnegative measurable function on a positive time interval.

**Conclusion.** The squared Hardy-average norm with weight t^(-1/2) is bounded by 16/9 times the squared input norm.

**Formal proof.** Use Cauchy–Schwarz with power weights and then Tonelli with the explicit tail primitive.

**Scope.** The estimate applies on every finite interval beginning at zero.

Lean declaration `DufetelleMath.Analysis.weighted_hardy_sq_le`
after `import Foundations.Analysis.WeightedCausalAverages`. [Lean source](../Foundations/Analysis/WeightedCausalAverages.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Hölder bound for the differential of a conditional implicit branch

`dfm.analysis.implicit-holder-differential` · Level A · Certified

**Hypotheses.** The differentiated implicit equations hold, the inverse state differential is bounded by 2B, the branch differential by K, and the total derivative has Hölder modulus M along a graph that stretches distance by at most 1+K.

**Conclusion.** The difference of branch derivatives is bounded by 2 B M (1+K)^(1+alpha) times the data distance to the power alpha.

**Formal proof.** Subtract the differentiated equations, apply the inverse at the first point, and multiply the Hölder increment by the state derivative bound and the graph distortion.

**Scope.** This is a conditional bound. The weighted drift and diffusion hypotheses for specific noncompact models are separate.

Lean declaration `DufetelleMath.Analysis.norm_implicitDerivative_sub_le_holder`
after `import Foundations.Analysis.ImplicitHolderTransfer`. [Lean source](../Foundations/Analysis/ImplicitHolderTransfer.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Initial-time Volterra damping with a zero trace

`dfm.analysis.initial-volterra-exponential-weight` · Level A · Certified

**Hypotheses.** The memory constants have an upper bound on every interval separated from zero.

**Conclusion.** An antitone damping rate defines a positive monotone weight, continuous away from zero and tending to zero at the initial point.

**Formal proof.** Take a nested supremum envelope with a reciprocal-time floor, then integrate the damping and exponentiate.

**Scope.** The result constructs the deterministic weight. The physical conditional density estimates supply the input envelope.

Lean declaration `DufetelleMath.Analysis.exists_initialVolterraWeight_of_locally_bounded`
after `import Foundations.Analysis.InitialVolterraWeight`. [Lean source](../Foundations/Analysis/InitialVolterraWeight.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Local smooth time jets and uniform contact on a compact spatial band

`dfm.analysis.local-calendar-leverage-contact` · Level A · Certified

**Hypotheses.** All spatial time-jet functions are smooth on an open neighborhood of a compact observation set.

**Conclusion.** A single smooth bounded positive leverage realizes the log-square time jets on the observation set and is one outside a compact spatial subset of the neighborhood.

**Formal proof.** Choose finitely many bump plateaux covering the observation set. The complement of the product of their complements is the common cutoff. Multiply the local jet data by the cutoff and apply the smooth Borel extension.

**Scope.** The theorem realizes a given jet sequence for the leverage. Uniform Taylor contact of two smooth surfaces follows once their time jets agree. The stochastic identification of the prescribed jets with the physical projection is a separate step.

Lean declaration `DufetelleMath.Analysis.exists_smooth_positive_leverage_of_local_logTimeJets`
after `import Foundations.Analysis.ParametricBorelExtension`. [Lean source](../Foundations/Analysis/ParametricBorelExtension.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Mixed variation equation of an analytic centered source branch

`dfm.analysis.centered-source-mixed-variation-equation` · Level A · Certified

**Hypotheses.** Use an analytic source on the combined state and data space and an analytic branch on which the centered residual is locally constant.

**Conclusion.** The state derivative applied to the mixed second variation equals the Hessian of the source on the full directions formed by the data and the first state variations.

**Formal proof.** Differentiate the residual twice along the branch. Its affine terms have zero second derivative, leaving the nonlinear source composed with the state and data map.

**Scope.** Uniqueness for the resulting linear equation follows when the state derivative is invertible.

Lean declaration `DufetelleMath.Analysis.centeredSourceBranch_mixed_variation_eq`
after `import Foundations.Analysis.PreconditionedSourceBranch`. [Lean source](../Foundations/Analysis/PreconditionedSourceBranch.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Off-center compensated price enclosure

`dfm.analysis.compensated-price-enclosure` · Level A · Certified

**Hypotheses.** The candidate and calibrated parameter lie in the same ball. The compensated derivative grows at most linearly with distance from the calibrated reference.

**Conclusion.** The absolute price error after residual compensation is at most H times the root distance budget times the sum of the reference distance and half the root distance budget.

**Formal proof.** Integrate the derivative of the compensated price on the segment from candidate to root and bound its distance from the reference.

**Scope.** The root distance is an input, available for example from a certified contraction residual.

Lean declaration `DufetelleMath.Analysis.abs_compensated_revaluation_sub_le`
after `import Foundations.Analysis.CompensatedPriceEnclosure`. [Lean source](../Foundations/Analysis/CompensatedPriceEnclosure.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positive realization of finite calendar variance jets

`dfm.analysis.positive-calendar-variance-realization` · Level A · Certified

**Hypotheses.** The formal variance has positive constant coefficient, the cutoff is one at the chosen strike, and the derivative order is within the prescribed degree.

**Conclusion.** The exponential extension has exactly the given variance derivatives at the activation date.

**Formal proof.** Use the formal logarithmic derivative and compare the binomial recurrences of the target series and the exponential profile.

**Scope.** This result treats prescribed formal jets. Identifying them with derivatives of the physical moment law requires separate regularity and realization results.

Lean declaration `DufetelleMath.Analysis.iteratedDeriv_positiveCalendarVarianceExtension_of_logJet`
after `import Foundations.Analysis.CalendarVarianceRealization`. [Lean source](../Foundations/Analysis/CalendarVarianceRealization.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Preconditioned calibration and dual price remainder with a general modulus

`dfm.analysis.preconditioned-dual-modulus` · Level A · Certified

**Hypotheses.** The preconditioned Jacobian is uniformly contractive on a ball and the price-minus-dual derivative admits a monotone centered bound.

**Conclusion.** The calibration has a unique root in the ball, with the explicit residual radius and a price remainder bounded by the modulus times that radius.

**Formal proof.** Use the preconditioned residual theorem and the mean-value estimate for the signed dual defect on the enclosing ball.

**Scope.** The contractive region and the modulus must be supplied for the market under consideration.

Lean declaration `DufetelleMath.Analysis.exists_preconditioned_shock_with_dual_modulus`
after `import Foundations.Analysis.PreconditionedDualModulus`. [Lean source](../Foundations/Analysis/PreconditionedDualModulus.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Projective complexification preserves the norm of bounded linear maps

`dfm.analysis.projective-complexification-operator-norm` · Level A · Certified

**Hypotheses.** Take a bounded real linear map between real normed spaces.

**Conclusion.** Its canonical complex-linear extension has the same operator norm in the projective complexification.

**Formal proof.** Apply the map to each real factor of a tensor representation. The infimum of the representation costs gives the upper bound. Test on the isometric image of the real space for the reverse bound.

**Scope.** The norm identity uses the projective norm on both complexifications.

Lean declaration `DufetelleMath.Analysis.Complexification.norm_extend`
after `import Foundations.Analysis.ProjectiveComplexification`. [Lean source](../Foundations/Analysis/ProjectiveComplexification.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Quantitative differentiation of a contractive fixed-point branch

`dfm.analysis.contractive-fixed-point-derivative` · Level A · Certified

**Hypotheses.** The fixed-point branch is locally Lipschitz, the update has a quadratic remainder along that branch, and its linear feedback operator has norm strictly below one.

**Conclusion.** The branch has a Fréchet derivative within the parameter domain. A Neumann inverse transfers the update remainder to the branch with a bound involving the reciprocal contractivity gap.

**Formal proof.** Invert identity minus the feedback operator, apply this inverse to the increment equation, and use the quadratic remainder and the branch Lipschitz budget.

**Scope.** The branch and the update remainder are given as hypotheses. Applying the result to stochastic calibration requires proving the latter from the model.

Lean declaration `DufetelleMath.Analysis.hasFDerivWithinAt_fixedPoint_of_quadratic_remainder`
after `import Foundations.Analysis.ContractiveFixedPointDerivative`. [Lean source](../Foundations/Analysis/ContractiveFixedPointDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Radial capacity for preconditioned calibration

`dfm.analysis.radial-market-capacity` · Level A · Certified

**Hypotheses.** A preconditioned market has a centered linear derivative budget with contraction factor below one. The preconditioned quote change fits in the integrated radial capacity.

**Conclusion.** The calibrated root is unique throughout the original ball. The smaller quadratic root bounds its norm. A candidate in the original ball has a residual enclosure, and a centered dual derivative budget bounds the price error.

**Formal proof.** Integrate the centered derivative on every radius and apply the contraction theorem on the smaller ball. Integrate the compensated derivative at the calibrated parameter.

**Scope.** The analytic budgets are inputs. Physical claims about available capacity require separate bounds for their specific market.

Lean declaration `DufetelleMath.Analysis.exists_calibration_of_radial_quadratic_capacity`
after `import Foundations.Analysis.RadialCalibrationCapacity`. [Lean source](../Foundations/Analysis/RadialCalibrationCapacity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Schur inversion and adjoint of a mixed curve and strike market

`dfm.analysis.mixed-market-schur-inverse` · Level A · Certified · Definition

**Hypotheses.** The derivative in curve coordinates is a continuous linear equivalence, and the strike Schur complement is a continuous linear equivalence.

**Conclusion.** The joint block derivative is a continuous linear equivalence, with explicit inverse sensitivities and separate curve and strike price adjoints.

**Formal proof.** Eliminate the curve coordinate first, solve the Schur system in the strike coordinate, and substitute back. Pair the resulting coordinates with the price derivative.

**Scope.** The block rank and derivative inputs have to be verified for the actual quote map.

Lean declaration `DufetelleMath.Analysis.mixedMarketBlockEquiv`
after `import Foundations.Analysis.MixedSchurComplement`. [Lean source](../Foundations/Analysis/MixedSchurComplement.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Schwartz exponential of a temperate exponent with quadratic decay

`dfm.analysis.schwartz-negative-quadratic-exponential` · Level A · Certified · Definition

**Hypotheses.** The real exponent is smooth with temperate growth, and a negative multiple of the square of the norm bounds it from above.

**Conclusion.** Its exponential defines a Schwartz function, with all weighted derivative seminorms finite.

**Formal proof.** For each derivative order, use the composition bound with the common temperate growth budget. Bound the polynomially weighted Gaussian by a single term of the exponential series.

**Scope.** The construction uses a strictly positive quadratic decay coefficient.

Lean declaration `DufetelleMath.Analysis.schwartzExpOfQuadraticUpperBound`
after `import Foundations.Analysis.SchwartzQuadraticExponential`. [Lean source](../Foundations/Analysis/SchwartzQuadraticExponential.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Second derivative bound for a preconditioned analytic residual branch

`dfm.analysis.preconditioned-analytic-branch-second-bound` · Level A · Certified

**Hypotheses.** Take a local analytic zero branch, a preconditioned state derivative within one half of the identity, a bound U1 on the first derivative, and a Hessian bound H2 on pairs of directions equipped with the sum norm.

**Conclusion.** The second Fréchet derivative has operator norm at most 2BH2(1+U1)^2.

**Formal proof.** Differentiate the residual equation twice to express the state Hessian through the inverse state derivative and the residual Hessian on the first-order directions. Combine the inverse and directional norm bounds.

**Scope.** The Hessian bound is an abstract hypothesis on the residual.

Lean declaration `DufetelleMath.Analysis.norm_iteratedFDeriv_two_preconditioned_branch_le`
after `import Foundations.Analysis.PreconditionedResidualRadii`. [Lean source](../Foundations/Analysis/PreconditionedResidualRadii.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Short initial cutoff of a continuous Bochner source

`dfm.analysis.continuous-source-initial-bochner-cutoff` · Level A · Certified

**Hypotheses.** Take a continuous source on a compact interval of positive length and a strictly positive Bochner norm budget.

**Conclusion.** There is a positive shorter length such that the source cut to the initial interval meets the prescribed L² budget.

**Formal proof.** Bound the L² norm of the cutoff by the supremum of the source times the square root of the interval length. Choose a positive length using this estimate.

**Scope.** The bounded source is represented almost everywhere in the Bochner space of the auxiliary interval.

Lean declaration `DufetelleMath.Analysis.exists_L2_initialIntervalSource_of_budget`
after `import Foundations.Analysis.ShortTimeSource`. [Lean source](../Foundations/Analysis/ShortTimeSource.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Short-time inversion of the half-Hardy market operator

`dfm.analysis.half-hardy-time-inverse` · Level A · Certified

**Hypotheses.** The time weight is bounded, measurable and nonnegative. The deviation from the identity minus one half of the weighted Hardy average has operator norm at most epsilon, with epsilon less than one half.

**Conclusion.** The market operator has a two-sided inverse of norm at most 1/(1/2−epsilon). The weighted average is a causal contraction and fixes the constant one under a positive lower weight.

**Formal proof.** Use the bounded Volterra numerator and divide pointwise by its weight integral on the maturity prefix. Positivity bounds the quotient by the essential-supremum norm. Apply the Neumann inverse and its resolvent bound.

**Scope.** The short-time deviation estimate for a specific model is a separate input. The theorem concerns the L-infinity pivot.

Lean declaration `DufetelleMath.Analysis.HardyTimeWeight.exists_inverse_shortTime_halfHardy`
after `import Foundations.Analysis.HardyTimeAverage`. [Lean source](../Foundations/Analysis/HardyTimeAverage.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Signed Hessian interval for revaluation

`dfm.analysis.signed-hessian-price-enclosure` · Level A · Certified

**Hypotheses.** The price has two derivatives on the segment. Each product of a Hessian entry with its two direction components lies in a specified signed interval.

**Conclusion.** The revaluation is in the Minkowski sum of its linear term and one half of the summed signed intervals.

**Formal proof.** Integrate the exact Taylor remainder against the nonnegative triangular weight and sum entrywise lower and upper bounds.

**Scope.** The bounds on the Hessian products and the derivative along the segment are inputs.

Lean declaration `DufetelleMath.Analysis.revaluation_mem_interval_of_hessian_cells`
after `import Foundations.Analysis.DirectionalPriceEnclosure`. [Lean source](../Foundations/Analysis/DirectionalPriceEnclosure.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Small-norm tail for the Banach-algebra exponential

`dfm.analysis.banach-exponential-small-norm-tail` · Level A · Certified

**Hypotheses.** The algebra is complete with a norm-one identity, and the argument has norm at most one half.

**Conclusion.** After k terms, the norm of the tail is at most twice the first omitted factorial majorant.

**Formal proof.** Move to the shifted summable series and majorize its terms by a geometric series.

**Scope.** The initial error is at the scaled argument. A separate bound propagates it through squaring.

Lean declaration `DufetelleMath.Analysis.norm_exp_sub_partial_sum_le`
after `import Foundations.Analysis.BanachExponentialTail`. [Lean source](../Foundations/Analysis/BanachExponentialTail.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Strong convergence of stable projected equations

`dfm.analysis.galerkin-strong-stability` · Level A · Certified

**Hypotheses.** The projections are contractive and converge strongly on the exact solution, and a uniform stability bound holds on their ranges.

**Conclusion.** Solutions of projected equations converge strongly to the exact solution.

**Formal proof.** Subtract the projected equations and use the stability estimate on the difference with the projected exact solution.

**Scope.** For adjoints, the same estimate acts on orthogonal compressions. The stability bound must be checked for the operator under consideration.

Lean declaration `DufetelleMath.Analysis.tendsto_galerkin_of_uniform_inverse`
after `import Foundations.Analysis.GalerkinStrongConvergence`. [Lean source](../Foundations/Analysis/GalerkinStrongConvergence.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Third derivative bound for a preconditioned analytic residual branch

`dfm.analysis.preconditioned-analytic-branch-third-bound` · Level A · Certified

**Hypotheses.** Take a local analytic zero branch, the preconditioned half-identity bound and directional sum-norm bounds H2 and H3 on the residual. Supply U1 and U2 on the first two branch derivatives.

**Conclusion.** The third Fréchet derivative has operator norm at most 2B times the sum of H3(1+U1)^3 and 3H2(1+U1)U2.

**Formal proof.** Differentiate the second residual equation. Apply the state inverse bound to the cubic residual term and the three Hessian terms, then take the multilinear operator norm.

**Scope.** The residual and branch derivative bounds are abstract hypotheses.

Lean declaration `DufetelleMath.Analysis.norm_iteratedFDeriv_three_preconditioned_branch_le`
after `import Foundations.Analysis.PreconditionedResidualRadii`. [Lean source](../Foundations/Analysis/PreconditionedResidualRadii.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Triangular recurrence for calendar variance jets

`dfm.analysis.calendar-variance-jet-quotient` · Level A · Certified

**Hypotheses.** The first fibre moment has nonzero constant coefficient and the formal variance matches the target multiplied by the zeroth moment.

**Conclusion.** The normalized coefficient at order n is uniquely determined by the stated binomial recurrence.

**Formal proof.** Write the coefficient of the product in derivative coordinates and split off the highest-order variance coefficient.

**Scope.** The recurrence identifies formal series coefficients. Physical realization of the jets requires regularity of the diffusion.

Lean declaration `DufetelleMath.Analysis.factorialJet_marketVariance_recursion`
after `import Foundations.Analysis.CalendarVarianceJets`. [Lean source](../Foundations/Analysis/CalendarVarianceJets.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unique integral Bochner adjoint of a terminal trace

`dfm.analysis.bochner-terminal-adjoint-representation` · Level A · Certified

**Hypotheses.** The source is Bochner L² of the dual of a real normed space with continuous linear Hilbert coordinates. The state operator is invertible and the terminal observation is bounded.

**Conclusion.** There is a unique Bochner L² primal adjoint that gives the terminal payoff by integrated source duality. Its original norm is bounded by the product of both Hilbert coordinate bounds, the terminal map norm, the payoff norm and the inverse operator norm.

**Formal proof.** Use the Hilbert coordinates on the pointwise dual and on the primal Bochner space. Riesz representation yields the integral pairing and inversion of the state operator gives uniqueness.

**Scope.** The theorem gives the energy norm of the adjoint. Higher spatial regularity uses separate coefficient estimates.

Lean declaration `DufetelleMath.Analysis.existsUnique_terminalTraceTransposition_bochner`
after `import Foundations.Analysis.BochnerDualRepresentation`. [Lean source](../Foundations/Analysis/BochnerDualRepresentation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Vanishing strike fluxes with nonvanishing density responses

`dfm.analysis.oscillatory-strike-flux-obstruction` · Level A · Certified

**Hypotheses.** The reference flux and density are nonnegative and have a positive common lower bound on the compact support of a smooth profile equal to one near the central strike.

**Conclusion.** At one fixed amplitude, the perturbed profiles stay nonnegative, the flux difference is of order inverse frequency squared, and the density response has zero mass and a fixed nonzero value at the centre.

**Formal proof.** Differentiate the oscillatory flux twice, use the plateau at the centre, and integrate its compactly supported derivatives. The uniform derivative bounds give a single admissible amplitude.

**Scope.** The statement concerns profiles coupled by the log-strike flux equation. It does not construct a stochastic model from the perturbed profiles.

Lean declaration `DufetelleMath.Analysis.exists_positive_oscillatoryStrikeFlux_perturbations`
after `import Foundations.Analysis.OscillatoryStrikeFlux`. [Lean source](../Foundations/Analysis/OscillatoryStrikeFlux.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weighted Fourier derivative estimate from translation differences

`dfm.analysis.fourier-derivative-difference-quotient-bound` · Level A · Certified

**Hypotheses.** Use real frequencies, nonnegative modal weights, and one bound for all finite sums of weighted squared difference multipliers near zero.

**Conclusion.** The differentiated Fourier square sum is summable and bounded by the same constant.

**Formal proof.** Differentiate the complex phase, pass to the limit in each finite sum, and use the bounded partial sum criterion for nonnegative series.

**Scope.** The result is a spectral estimate. Comparison with a particular Sobolev norm uses its Fourier realization.

Lean declaration `DufetelleMath.Analysis.fourierDerivative_summable_of_differenceQuotient_bound`
after `import Foundations.Analysis.FourierDifferenceQuotient`. [Lean source](../Foundations/Analysis/FourierDifferenceQuotient.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Adjoint-corrected payoff error for a nonlinear residual

`dfm.analysis.nonlinear-residual-payoff-error` · Level B · Certified

**Hypotheses.** A closed ball is invariant under the preconditioned residual iteration, its derivative norm is bounded by a number below one, and the residual has a uniform Hessian bound there.

**Conclusion.** There is a unique zero in the ball. The error of the adjoint-corrected payoff at a reconstructed point is bounded by the product of the adjoint defect and the state error budget plus one half of the Hessian budget times the squared state error budget and the adjoint norm.

**Formal proof.** Apply the contraction mapping theorem on the closed ball and pair the residual Taylor identity with the trial adjoint.

**Scope.** Applications supply the invariant ball, derivative budgets and appropriate state and source spaces.

Lean declaration `DufetelleMath.Analysis.exists_corrected_payoff_error`
after `import Foundations.Analysis.NonlinearResidualPayoff`. [Lean source](../Foundations/Analysis/NonlinearResidualPayoff.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic binomial series in real or complex Banach algebras

`dfm.analysis.banach-binomial-analytic-unit-ball` · Level B · Certified

**Hypotheses.** Use a complete normed algebra over the real or complex field and a real exponent with absolute value at most one.

**Conclusion.** The binomial multilinear series represents its sum analytically throughout the open unit ball.

**Formal proof.** The binomial recurrence bounds every coefficient by one. The multilinear coefficient norms at positive degrees satisfy the same bound, giving radius at least one.

**Scope.** The claim concerns the series based at the unit of the algebra.

Lean declaration `DufetelleMath.Analysis.binomialSeries_hasFPowerSeriesOnBall_of_abs_le_one`
after `import Foundations.Analysis.BanachBinomial`. [Lean source](../Foundations/Analysis/BanachBinomial.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic prices of smooth payoffs at finitely many dates

`dfm.analysis.analytic-fourier-marked-prices` · Level B · Certified

**Hypotheses.** The payoff is smooth and compactly supported. The Fourier marks have measurable analytic price sections on a common complex disc with polynomial frequency bounds. On the real line they agree with the marks under the finite joint observation law.

**Conclusion.** The payoff price extends analytically along the line. Its first derivative is the Fourier integral of the section derivatives, and its half-disc remainder has the exact Cauchy factor with the integrated frequency envelope.

**Formal proof.** Apply Fourier inversion and Fubini to the joint observation law. Integrate Cauchy coefficients with the polynomial envelope controlled by the Schwartz transform.

**Scope.** Construction and estimates of the physical propagators for a specified model are required to supply the marked sections.

Lean declaration `DufetelleMath.Analysis.analytic_extension_compact_payoff_of_marked_prices`
after `import Foundations.Analysis.FourierMarkedPayoff`. [Lean source](../Foundations/Analysis/FourierMarkedPayoff.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic terminal propagation of a dense Hilbert pivot

`dfm.analysis.analytic-dense-pivot-terminal-propagation` · Level B · Certified

**Hypotheses.** In a neighborhood of the parameter, the form classes have the common energy budget and an invertible zero-trace evolution. The coefficient class varies analytically and the energy embedding has dense range in the pivot.

**Conclusion.** The actual homogeneous terminal response is analytic as a bounded operator on the full pivot.

**Formal proof.** The difference of the weak states is the zero-trace solution forced by the coefficient change on the reference state. Continuous trace uniqueness identifies the analytic correction, and terminal evaluation is bounded linear.

**Scope.** The operator acts on pivot data and uses the supplied local energy and invertibility hypotheses.

Lean declaration `DufetelleMath.Analysis.analyticAt_denseInitialPivotTerminal`
after `import Foundations.Analysis.AnalyticDensePivotPropagation`. [Lean source](../Foundations/Analysis/AnalyticDensePivotPropagation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Bounded fixed-pivot inverse by Galerkin approximation

`dfm.analysis.fixed-pivot-galerkin-inverse` · Level B · Certified

**Hypotheses.** The trial space is a separable real Hilbert space. The fixed pivot form is positive definite and symmetric. The continuous family of spatial forms is bounded and satisfies a uniform Gårding estimate.

**Conclusion.** The zero-trace evolution operator is a continuous linear equivalence onto the square-integrable dual source space. Its inverse controls the state and the weak time derivative.

**Formal proof.** Solve on finite-dimensional trial spaces by an invertible pivot mass. The uniform energy estimate permits a weak Galerkin limit tested in time against dense spatial tests. The graph bound gives uniqueness and controls the inverse.

**Scope.** The inverse uses a fixed pivot and assumes the Gårding estimate.

Lean declaration `DufetelleMath.Analysis.exists_zeroTraceEvolutionEquiv_of_continuous_garding`
after `import Foundations.Analysis.FixedPivotGalerkinExistence`. [Lean source](../Foundations/Analysis/FixedPivotGalerkinExistence.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Bounded smooth market jets in the complete scalar price and time graph

`dfm.analysis.weighted-scalar-smooth-market-jet` · Level B · Certified

**Hypotheses.** A positive continuous finite-mass price weight and a bounded continuous-in-time family of smooth price derivatives up to the required order.

**Conclusion.** The complete scalar price and time graph contains the specified jet and represents each declared derivative, with a bound in terms of the common derivative budget, weight mass and square root of the horizon.

**Formal proof.** Embed each bounded continuous derivative in the weighted pivot, use classical integration by parts on compact tests, and assemble the strong and Bochner coordinates.

**Scope.** The construction acts at a fixed price weight.

Lean declaration `DufetelleMath.Analysis.exists_weightedScalarPriceTimeJet_of_smooth`
after `import Foundations.Analysis.WeightedScalarSmoothPriceTimeJet`. [Lean source](../Foundations/Analysis/WeightedScalarSmoothPriceTimeJet.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Bounded transport of finite weak jets

`dfm.analysis.weak-finite-jet-transport` · Level B · Certified

**Hypotheses.** A bounded state map commutes with the value and weak-derivative tests through the same map of observations for each test.

**Conclusion.** The induced map of finite weak jets has operator norm bounded by the state map, with a bound independent of the jet order.

**Formal proof.** Apply the same state map to each coordinate. The commuting tests preserve consecutive weak derivative identities and the supremum norm retains the coordinate budget.

**Scope.** The commuting test identities are supplied as hypotheses.

Lean declaration `DufetelleMath.Analysis.norm_weakFiniteJetGraphMap_le`
after `import Foundations.Analysis.WeakFiniteJetGraphMap`. [Lean source](../Foundations/Analysis/WeakFiniteJetGraphMap.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Chebyshev–Lobatto mixed derivative tail on the physical square

`dfm.analysis.chebyshev-lobatto-physical-tensor-tail` · Level B · Certified

**Hypotheses.** Separate holomorphy and a common norm bound on the disk, with the scaled Bernstein ellipses lying in that disk.

**Conclusion.** The exact tensor Lobatto interpolant has the published mixed derivative error bound in the physical coordinates.

**Formal proof.** Apply Cauchy twice, reconstruct the real profile, fold its modes exactly, and differentiate the series under a summable dominating bound.

**Scope.** The theorem bounds the analytic interpolation error from exact node prices.

Lean declaration `DufetelleMath.Analysis.norm_ellipseLobattoVolatilityInterpolant_mixed_error_le`
after `import Foundations.Analysis.ChebyshevLobattoPhysicalTensorTail`. [Lean source](../Foundations/Analysis/ChebyshevLobattoPhysicalTensorTail.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Common directional discs and the half-ball error of a marked price

`dfm.analysis.fixed-marked-price-cauchy` · Level B · Certified

**Hypotheses.** A real normed parameter space and a fixed initial state in a real Hilbert space. The marked variational price satisfies the fixed-data adjoint identity and is analytic at the market.

**Conclusion.** One positive radius r and price bound P work on the closed complex discs of every real direction of norm at most one. For every real increment of norm at most r/2 the error after the adjoint term is bounded by 2P times its squared norm divided by r².

**Formal proof.** Majorize the directional Taylor coefficients by the norms of the real multilinear coefficients. Identify the first derivative on each complex disc and apply the Cauchy estimate with the normalized real increment.

**Scope.** The radius and common majorant are existential. This gives no numerical calibration for an observed surface.

Lean declaration `DufetelleMath.Analysis.IsFixedMarkedPriceAt.cauchy`
after `import Foundations.Analysis.FixedMarkedPrice`. [Lean source](../Foundations/Analysis/FixedMarkedPrice.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Complete weighted scalar price jets with strong and square-time coordinates

`dfm.analysis.weighted-scalar-price-time-jet` · Level B · Certified

**Hypotheses.** Continuous positive price weight and a nonnegative initial horizon. Adjacent spatial derivatives obey the compact distributional tests.

**Conclusion.** The lower-order continuous trace and the square-time jet with one extra spatial derivative form a complete graph. Bounded compatible coordinates assemble in the graph.

**Formal proof.** Use kernels of weighted smooth-test pairings and a Bochner graph over order restriction. Compact weak tests make the scalar jet unique from its order-zero coordinate.

**Scope.** The norm and the graph concern a single positive spatial weight. Uniform multipliers are obtained from compatible local representatives with a common bound.

Lean declaration `DufetelleMath.Analysis.completeSpace_weightedScalarPriceTimeJet`
after `import Foundations.Analysis.WeightedScalarPriceJet`. [Lean source](../Foundations/Analysis/WeightedScalarPriceJet.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Complex residual tube root and price error

`dfm.analysis.complex-residual-tube` · Level B · Certified

**Hypotheses.** The market and price maps are bounded analytic maps on a complex ball. The preconditioned center defect plus the Cauchy tube bound is contractive and the modified residual fits in the smaller ball.

**Conclusion.** The perturbed market target has a unique solution in the ball. The preconditioned residual bounds the parameter error and the remaining complex radius controls the price error.

**Formal proof.** Use a second-derivative Cauchy estimate on the tube and apply the preconditioned residual theorem. Use a first-derivative Cauchy estimate for the price.

**Scope.** The result uses the given complex bounds and preconditioner. A separate symmetry statement identifies roots on a real slice.

Lean declaration `DufetelleMath.Analysis.exists_root_and_price_bound_of_complexBall_tube`
after `import Foundations.Analysis.ComplexResidualTube`. [Lean source](../Foundations/Analysis/ComplexResidualTube.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Continuous Hilbert pivot representative of a zero-trace Bochner graph

`dfm.analysis.zero-trace-continuous-hilbert-pivot` · Level B · Certified

**Hypotheses.** The state and its pivot-mass derivative are square integrable on a finite interval. Their Bochner primitive relation has zero initial trace.

**Conclusion.** The state admits a continuous representative in the pivot with zero initial value. Its squared pivot norm at every time is at most twice the product of the two time L2 norms.

**Formal proof.** Extend the fields by zero, average their backward translates in Bochner L2, and use the exact energy identity for the regularized primitives to obtain a uniform limit.

**Scope.** The result uses a fixed Hilbert pivot and zero initial data.

Lean declaration `DufetelleMath.Analysis.exists_continuousPivotTrace_of_zeroTraceTimeGraph`
after `import Foundations.Analysis.ZeroTracePivotContinuity`. [Lean source](../Foundations/Analysis/ZeroTracePivotContinuity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Dense centered Galerkin test spans from a split mean

`dfm.analysis.centered-galerkin-test-core` · Level B · Certified

**Hypotheses.** A dense test set lies in a separable real normed space. The mean has a continuous linear right inverse.

**Conclusion.** Corrected tests selected from the dense set generate increasing finite-dimensional subspaces whose union is dense in the kernel of the mean.

**Formal proof.** Project by subtracting the right inverse applied to the mean. Continuity transfers density to the kernel. Take finite initial spans of a dense test sequence.

**Scope.** The physical graph and boundedness of the physical section are separate inputs.

Lean declaration `DufetelleMath.Analysis.exists_centered_galerkin_test_spans`
after `import Foundations.Analysis.GalerkinStrongConvergence`. [Lean source](../Foundations/Analysis/GalerkinStrongConvergence.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit dissipative bounds for an energy given by a time primitive

`dfm.analysis.dissipative-energy-integral-budget` · Level B · Certified

**Hypotheses.** The energy is a continuous zero-trace primitive of an integrable rate, with square-integrable gradient and source terms. Supply the almost-everywhere energy budget and a comparison of the squared state with the weighted energy.

**Conclusion.** The Appendix A constants L and S bound the squared state uniformly and the squared gradient integral over the full interval.

**Formal proof.** Absorb the mixed terms pointwise and integrate. Apply the dissipative estimate to an absolutely continuous majorant built from the continuous energy and the total squared source.

**Scope.** In a parabolic application the primitive and the almost-everywhere rate inequality are obtained from the operator and its time graph.

Lean declaration `DufetelleMath.Analysis.dissipative_energy_bounds_of_integral_budget`
after `import Foundations.Analysis.DissipativeEnergyBudget`. [Lean source](../Foundations/Analysis/DissipativeEnergyBudget.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Finite discrete Gronwall inequality

`dfm.analysis.discrete-gronwall` · Level B · Certified

**Hypotheses.** A real sequence on a finite index range obeys the cumulative bound with nonnegative constants e and c.

**Conclusion.** Each admissible term is bounded by the exponential majorant with initial scale e.

**Formal proof.** Induct on the index using the finite geometric comparison, then bound powers of 1+c by the exponential.

**Scope.** Check the index range and the actual cumulative inequality before applying the bound.

Lean declaration `DufetelleMath.Analysis.finite_discrete_gronwall_exp`
after `import Foundations.Analysis.DiscreteGronwall`. [Lean source](../Foundations/Analysis/DiscreteGronwall.lean)

This result was already indexed in release 1.0.0.

[Compiled application](../Examples/DisciplinaryAnalysis.lean)

### Galerkin energy with exponentially tilted mass

`dfm.analysis.moving-mass-galerkin-energy` · Level B · Certified

**Hypotheses.** The finite test family is independent modulo the reference measure. A common exponential envelope controls the mass entries and their first factor moments. The stiffness matrix is continuous in time and the source is integrable.

**Conclusion.** The Galerkin curve attains the initial trace and satisfies the almost-everywhere energy balance with the factor-weighted mass term at exactly half the tilt speed.

**Formal proof.** Prove positivity of the mass matrix from its weighted squared norm and invert it on the full interval. Solve the resulting integral equation by the factorial Volterra estimate and differentiate the finite quadratic form.

**Scope.** Passing to the closed physical energy domain requires uniform current estimates and approximation by the chosen test spaces.

Lean declaration `DufetelleMath.Analysis.exists_expTilt_galerkin_energy_curve`
after `import Foundations.Analysis.MovingMassGalerkin`. [Lean source](../Foundations/Analysis/MovingMassGalerkin.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Gårding energy bound with an affine initial pivot trace

`dfm.analysis.affine-weak-pivot-energy` · Level B · Certified

**Hypotheses.** An affine initial state in the spatial energy domain and a zero-trace weak time graph satisfy a pointwise Gårding bound with square-integrable forcing.

**Conclusion.** The uniform pivot energy and accumulated space energy admit explicit bounds depending on the initial pivot norm and the forcing budget.

**Formal proof.** Backward time differences test the weak affine equation by its state. The resulting integrated upper energy inequality closes by Gronwall with its initial contribution.

**Scope.** The estimate applies to initial states in the spatial domain. The bound supplies the estimate for extension by density to the full pivot.

Lean declaration `DufetelleMath.Analysis.affineZeroTracePivot_garding_budget`
after `import Foundations.Analysis.AffineTimeGraphPivotBudget`. [Lean source](../Foundations/Analysis/AffineTimeGraphPivotBudget.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Gårding inverse for bounded actions on Bochner states

`dfm.analysis.pivot-action-inverse` · Level B · Certified

**Hypotheses.** A bounded injective map from a separable real Hilbert space into a real Hilbert pivot, finite nonnegative horizon. A bounded map from the time L² energy space into the time L² dual satisfies the Gårding estimate almost everywhere for each energy state, with a positive lower constant and nonnegative pivot penalty.

**Conclusion.** The sum of the dual time derivative and this action is an invertible bounded map from the zero-trace graph to the time L² dual.

**Formal proof.** Use a constant Riesz form as the starting point. A coercive pairing estimate bounds the full graph norm along the segment. Uniform continuation of invertibility gives the inverse at the terminal operator.

**Scope.** There is no requirement that the action be given by a strongly measurable path in operator norm. The statewise Gårding estimate is still required.

Lean declaration `DufetelleMath.Analysis.isInvertible_pivotActionEvolution`
after `import Foundations.Analysis.PivotActionInverse`. [Lean source](../Foundations/Analysis/PivotActionInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Higher derivative bounds for a smooth linear equation

`dfm.analysis.smooth-linear-evolution-derivative-bound` · Level B · Certified

**Hypotheses.** The bounded operator, load and solution paths are smooth to the stated order. At the point of differentiation the operator controls the state norm by a bounded inverse estimate.

**Conclusion.** The derivative norm is controlled by the norm of the load derivative and an explicit binomial sum involving operator derivatives and lower-order solution derivatives.

**Formal proof.** Freeze the operator at the base point, differentiate the equation with its operator defect moved to the load, and apply the bounded bilinear derivative estimate. The defect vanishes at the base point, so only lower-order solution terms contribute.

**Scope.** The result uses smoothness of the three paths and a pointwise inverse estimate. It is applicable to the full zero-trace evolution graph.

Lean declaration `DufetelleMath.Analysis.norm_iteratedDeriv_solution_of_linear_eq`
after `import Foundations.Analysis.SmoothLinearEvolutionDerivativeBound`. [Lean source](../Foundations/Analysis/SmoothLinearEvolutionDerivativeBound.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Homogeneous state and trace from dense Hilbert pivot initial data

`dfm.analysis.dense-initial-pivot-evolution-state` · Level B · Certified

**Hypotheses.** The spatial energy space maps densely into the Hilbert pivot. A homogeneous zero-trace evolution inverse and a Gårding estimate are available.

**Conclusion.** The homogeneous solution state extends boundedly from spatial initial conditions to all pivot initial conditions. Its Bochner state realizes the extended continuous trace.

**Formal proof.** The affine energy estimate depends only on the initial pivot norm. Extend the linear state and trace maps from the dense image, then use closedness of their continuous image graph.

**Scope.** This theorem identifies the extended Bochner state with the continuous trace. The weak equation for rough initial data and the stochastic interpretation have separate obligations.

Lean declaration `DufetelleMath.Analysis.denseInitialPivotBochnerState_spec`
after `import Foundations.Analysis.DenseInitialPivotState`. [Lean source](../Foundations/Analysis/DenseInitialPivotState.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Integrated dissipation for finite Galerkin systems with moving mass

`dfm.analysis.moving-galerkin-integrated-dissipation` · Level B · Certified

**Hypotheses.** The exponential test weights have common moment envelopes, the tests are independent and the selected finite stiffness and source satisfy the stated differential energy budget.

**Conclusion.** The Galerkin solution has the prescribed initial trace, an absolutely continuous energy, and an integrated bound for the energy and dissipation with an integrable source.

**Formal proof.** Use the integral equation for each coefficient, differentiate the moving quadratic form almost everywhere, and integrate the inequality with an exponential factor.

**Scope.** Uniform verification of the physical stiffness and source budgets is needed to pass to the closed infinite-dimensional problem.

Lean declaration `DufetelleMath.Analysis.exists_expTilt_galerkin_energy_bound`
after `import Foundations.Analysis.MovingMassGalerkin`. [Lean source](../Foundations/Analysis/MovingMassGalerkin.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Linearity of observed finite derivatives of strong orbits

`dfm.analysis.observed-orbit-finite-jet-linearity` · Level B · Certified

**Hypotheses.** Two orbits of a linear family with a common finite order of strong differentiability and a bounded linear observation.

**Conclusion.** The observed derivative of any linear combination equals the same combination of the observed derivatives.

**Formal proof.** Expand the orbit using its linear maps, apply additivity and scalar linearity of the iterated derivative, and commute the observation with the combination.

**Scope.** The differentiability of the two orbits is a hypothesis.

Lean declaration `DufetelleMath.Analysis.observed_iteratedDeriv_linearCombination`
after `import Foundations.Analysis.ObservedOrbitJetLinearity`. [Lean source](../Foundations/Analysis/ObservedOrbitJetLinearity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Lobatto interpolation error for analytic Bernstein ellipse profiles

`dfm.analysis.bernstein-ellipse-lobatto-error` · Level B · Certified

**Hypotheses.** A complex Banach-valued profile is holomorphic on a neighborhood of the ellipse image and bounded by H on the outer circle of radius β greater than one.

**Conclusion.** The degree-p Chebyshev polynomial with aliased coefficients interpolates every Lobatto node and has uniform error at most 4 H (β⁻¹)^(p+1)/(1-β⁻¹).

**Formal proof.** Deform each Laurent coefficient contour to radius β, reconstruct the profile by its even Fourier series, and group the folded modes to bound the discarded tail.

**Scope.** The profile bound and holomorphy conditions are inputs. Price oracle, numerical coefficient errors and campaign data require independent verification.

Lean declaration `DufetelleMath.Analysis.ellipseLobattoInterpolant_nodes_and_error`
after `import Foundations.Analysis.ChebyshevBernsteinEllipse`. [Lean source](../Foundations/Analysis/ChebyshevBernsteinEllipse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Mixed Sobolev closure for interval sections

`dfm.analysis.mixed-sobolev-closure` · Level B · Certified

**Hypotheses.** Take an ordered real interval and a sigma-finite parameter measure. Supply the measurable approximating sections, their derivative fields and the mixed bounds specified by the theorem, with almost-everywhere convergence on the same sequence.

**Conclusion.** The limit has absolutely continuous representatives on almost every section, a jointly measurable derivative, and the controlled mixed norm.

**Formal proof.** Build scalar primitive representatives, recover a measurable derivative by difference quotients, then use sectional lower semicontinuity and Fatou in the parameter.

**Scope.** This is one-dimensional in the differentiated variable. The energy and convergence hypotheses refer to the same sequence.

Lean declaration `DufetelleMath.Analysis.mixed_sobolev_primitive_closure`
after `import Foundations.Analysis.MixedSobolevPrimitiveClosure`. [Lean source](../Foundations/Analysis/MixedSobolevPrimitiveClosure.lean)

### Mixed time and price band budgets for the two physical flux weights

`dfm.analysis.cir-mixed-physical-price-flux-bands` · Level B · Certified

**Hypotheses.** Finite price band, square-integrable vector jets, and the complementary time and band bounds for the scalar multiplier and vector state.

**Conclusion.** The complete finite Leibniz combination is square-integrable in time and price at both weight levels. Its representatives give the ordinary sectionwise formula almost everywhere.

**Formal proof.** At the light level the two highest scalar orders use the strong vector band norm. At the heavy level only the top scalar order uses the square-time vector band norm. Binomial summation controls the total.

**Scope.** The product bound is local on a band and takes the underlying scalar and vector section bounds as input.

Lean declaration `DufetelleMath.Analysis.norm_lightMixedPriceFluxJet_le`
after `import Foundations.Analysis.MixedPriceJetFluxBudget`. [Lean source](../Foundations/Analysis/MixedPriceJetFluxBudget.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Neumann inversion in the periodic Sobolev time algebra

`dfm.analysis.periodic-sobolev-neumann-inverse` · Level B · Certified

**Hypotheses.** Use the renormalized real time graph on the unit torus at order s at least four. The perturbation norm is at most one half.

**Conclusion.** One plus the perturbation is a unit. Its inverse has norm at most the norm of the unit plus two.

**Formal proof.** Use the compatible pointwise product and rescale the sum norm by the tame multiplication constant. Completeness lets the geometric series converge. Bound its positive-degree tail by a scalar geometric series.

**Scope.** The result uses real fields and the norms of the periodic derivative graphs.

Lean declaration `DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra.isUnit_one_add_and_norm_inverse_le`
after `import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicSobolevTimeAlgebra.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Radial calibration capacity from individual quote derivatives

`dfm.analysis.radial-capacity-from-price-rows` · Level B · Certified

**Hypotheses.** A finite quote map and its price have continuous derivatives on the prescribed ball. The approximate inverse is invertible, the quote rows have centered derivative budgets, and the origin dual risk cancels the price derivative.

**Conclusion.** The absolute preconditioner matrix yields the centered derivative budget. A shock within the radial capacity has a unique calibration in the original ball, with the smaller explicit root radius and quadratic dual price remainder.

**Formal proof.** Expand the preconditioner in the finite-coordinate basis and use the absolute entry row bound in the supremum norm. Apply the radial inverse and sum the quote moduli against the absolute dual coefficients.

**Scope.** The certificate uses analytic row moduli and an approximate inverse supplied for the market.

Lean declaration `DufetelleMath.Analysis.exists_radialCalibration_of_priceRows`
after `import Foundations.Analysis.RadialCapacityFromPriceRows`. [Lean source](../Foundations/Analysis/RadialCapacityFromPriceRows.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Tame multiplication in the periodic Sobolev graph

`dfm.analysis.periodic-sobolev-tame-product` · Level B · Certified

**Hypotheses.** Both factors belong to the unit-periodic Sobolev graph of order r+1 with r at least four. Lower norms use spatial restriction to order r.

**Conclusion.** The product belongs to the same graph. Its norm is bounded by 4 times 2 to the power r+1 times the sum of the two products of a lower norm and a higher norm.

**Formal proof.** Bound the smaller derivative in each Leibniz term by the continuous order-two embedding. Sum the binomial coefficients and extend the multiplication from the dense smooth core.

**Scope.** The numerical constant is stated in the maximum norm of the derivative tuple.

Lean declaration `DufetelleMath.MathematicalFinance.norm_periodicUnitSobolevProduct_le`
after `import DufetelleMath.MathematicalFinance.PeriodicUnitSobolevProduct`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicUnitSobolevProduct.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Two-fixing payoff expectations from finite Fourier–Fejér sums

`dfm.analysis.two-fixing-fourier-fejer-prices` · Level B · Certified

**Hypotheses.** A finite pricing measure and a bounded measurable payoff continuous at almost every point for that measure.

**Conclusion.** Finite joint characteristic sums of tensor Fejér means converge to the payoff expectation.

**Formal proof.** The normalized positive product kernels concentrate at the origin. Dominated convergence passes pointwise convergence to the expectation, and finite Fourier expansion identifies each approximant.

**Scope.** The theorem uses the pricing measure and its characteristic expectations as inputs.

Lean declaration `DufetelleMath.Analysis.tendsto_fourierTensorFejer_characteristic_payoff`
after `import Foundations.Analysis.FejerTensorCharacteristicConvergence`. [Lean source](../Foundations/Analysis/FejerTensorCharacteristicConvergence.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform weighted Sobolev band trace for Hilbert-valued price states

`dfm.analysis.weighted-hilbert-price-sobolev-band` · Level B · Certified

**Hypotheses.** A separable real Hilbert fibre, a continuous strictly positive price weight with a positive floor on a unit band, and a state and weak derivative in the weighted Bochner square norm.

**Conclusion.** Restriction to the continuous representative on the band is a bounded real linear map with norm at most twice the reciprocal square root of the weight floor.

**Formal proof.** Reconstruct the Bochner primitive from scalar tests against a dense sequence. Weighted measure comparison on the band transfers both square norms, and the interval primitive estimate gives the supremum budget.

**Scope.** Membership in the weak derivative graph is a hypothesis of the band trace estimate.

Lean declaration `DufetelleMath.Analysis.exists_weightedHilbertPriceSobolevBandOperator`
after `import Foundations.Analysis.WeightedHilbertPriceSobolevBand`. [Lean source](../Foundations/Analysis/WeightedHilbertPriceSobolevBand.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak Leibniz rule for absolutely continuous price jets

`dfm.analysis.weak-price-jet-leibniz` · Level B · Certified

**Hypotheses.** Two finite scalar jets on an interval, with absolutely continuous representatives below the top order and next jets equal to their derivatives almost everywhere.

**Conclusion.** The product jets defined by the binomial Leibniz formula are absolutely continuous below the top order and have the next product jet as their derivative almost everywhere.

**Formal proof.** Collect the finitely many almost-everywhere derivative identities, use differentiation of bounded finite products and sums, and reindex the two sums by Pascal arithmetic.

**Scope.** The statement concerns scalar absolutely continuous functions on a price band.

Lean declaration `DufetelleMath.Analysis.scalarPriceJetProduct_AC_derivative`
after `import Foundations.Analysis.WeakScalarPriceJetLeibniz`. [Lean source](../Foundations/Analysis/WeakScalarPriceJetLeibniz.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak Leibniz tests for a scalar-vector price jet

`dfm.analysis.weak-vector-price-jet-product` · Level B · Certified

**Hypotheses.** Locally integrable finite scalar and observed vector jets satisfying consecutive weak derivative identities.

**Conclusion.** Every continuous linear observation of the vector Leibniz expressions satisfies the corresponding weak derivative identities.

**Formal proof.** Apply the observation to the finite binomial sum and use the scalar weak Leibniz theorem for both observed jets.

**Scope.** The weak derivative statement is expressed through the given continuous linear observation.

Lean declaration `DufetelleMath.Analysis.vectorPriceJetProduct_weakTest`
after `import Foundations.Analysis.WeakVectorPriceJetProductTests`. [Lean source](../Foundations/Analysis/WeakVectorPriceJetProductTests.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak parabolic evolution from arbitrary initial pivot data

`dfm.analysis.dense-pivot-weak-evolution` · Level B · Certified

**Hypotheses.** The spatial energy space embeds densely in the Hilbert pivot. The bounded form class has an invertible zero-trace evolution and satisfies the given Gårding estimate.

**Conclusion.** The homogeneous energy response to arbitrary pivot data satisfies the weak primitive equation with exactly that initial datum. The energy state is unique.

**Formal proof.** The formula holds on energy initial states by affine zero-trace correction and passes to the dense pivot as an identity between bounded maps. The difference of any two solutions belongs to the kernel of the zero-trace evolution.

**Scope.** The estimate and equation use the given form-class inverse and its energy bound.

Lean declaration `DufetelleMath.Analysis.denseInitialPivotBochnerState_equation`
after `import Foundations.Analysis.DenseInitialPivotEquation`. [Lean source](../Foundations/Analysis/DenseInitialPivotEquation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak spatial derivative in the zero-trace Bochner evolution graph

`dfm.analysis.zero-trace-spatial-derivative` · Level B · Certified

**Hypotheses.** The spatial maps commute through the mass pairing. In the Hilbert-valued time graph, spatial differences obey a first-order norm bound and converge on scalar test coordinates.

**Conclusion.** The spatial test limits are realized by an element of the same zero-trace time graph with norm bounded by the difference quotient constant.

**Formal proof.** Transport the dual derivative by Riesz representation, obtain a subsequence weak in both Bochner coordinates, and pass to the zero-trace primitive identity and the scalar test limits.

**Scope.** The difference quotient bound is required in the entire time graph.

Lean declaration `DufetelleMath.Analysis.exists_zeroTraceTimeGraph_spatialDerivative_of_differenceBound`
after `import Foundations.Analysis.ZeroTraceSpatialDerivative`. [Lean source](../Foundations/Analysis/ZeroTraceSpatialDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)


## Measure theory

### Coordinate law of almost everywhere consistent Markov transitions

`dfm.measure-theory.transition-path-law` · Level B · Certified

**Hypotheses.** A linearly ordered clock, a nonempty Polish state space with its Borel structure and probability marginals transported by Markov kernels. For each ordered triple the kernels compose almost everywhere under its first marginal.

**Conclusion.** One probability law on the full product realizes all finite histories. Restricting to any finite family of observations before a terminal date gives the law obtained by the corresponding sequence of restrictions and transitions.

**Formal proof.** Each history produces a measure dominated by the marginal. This permits omission of unobserved grid times. Construct finite laws by appending the greatest date, then extend the projective system by compact approximation of cylinders and the Carathéodory construction.

**Scope.** The path space carries the product sigma algebra. Sample continuity needs a separate estimate.

Lean declaration `DufetelleMath.MeasureTheory.IsConsistentTransitionFamily.exists_pathLaw`
after `import Foundations.MeasureTheory.TransitionPathLaw`. [Lean source](../Foundations/MeasureTheory/TransitionPathLaw.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Fourth moment of an increment from eventwise integral estimates

`dfm.measure-theory.fourth-estimate-event-bounds` · Level B · Certified

**Hypotheses.** A probability space, measurable state observations, a bounded real observable and an integrable cost with uniformly bounded expectations. On each initial event and for each deterministic center, the fourth power has an integral identity with feedback coefficient 1/(2h) and cost multiplier K h on the interval of length h.

**Conclusion.** The fourth moment of the increment is at most 2 K M h², where M bounds the mean cost. No bound on the observable enters this constant.

**Formal proof.** Sum over a finite partition of the initial observable before taking the supremum of the time-dependent moment. Absorb half the supremum and pass to bounded simple approximations of the initial value by dominated convergence.

**Scope.** The eventwise generator estimate and the uniform expected cost must be proved for the model separately.

Lean declaration `DufetelleMath.MeasureTheory.fourth_estimate_of_event_bounds`
after `import Foundations.MeasureTheory.FourthEventEstimate`. [Lean source](../Foundations/MeasureTheory/FourthEventEstimate.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Markov kernels for a positive conservative evolution of densities in L²

`dfm.measure-theory.positive-l2-kernel-flow` · Level B · Certified

**Hypotheses.** A linearly ordered clock, a nonempty standard Borel state space, a finite pivot measure and finite time-dependent references dominated by it. Reference integration is continuous on the pivot. The bounded linear evolution preserves positivity and signed mass and satisfies identity and composition.

**Conclusion.** One transition family transports every nonnegative pivot density, fixes the diagonal and sends each reference to a law dominated by the next reference. For each ordered triple the kernels compose almost everywhere under the starting reference.

**Formal proof.** Test on indicators and apply Riesz representation. Disintegrate event laws using rational half-lines, Radon–Nikodym derivatives and a measurable Stieltjes construction. Density of the indicator span extends the identity. Uniqueness of kernels on restrictions gives composition.

**Scope.** Exceptional starting states may depend on the dates. No simultaneous measurability in the dates is asserted.

Lean declaration `DufetelleMath.MeasureTheory.exists_L2KernelFlow`
after `import Foundations.MeasureTheory.L2KernelFlow`. [Lean source](../Foundations/MeasureTheory/L2KernelFlow.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Product L² to Bochner fibre L² section isometry

`dfm.measure-theory.product-l2-section-isometry` · Level B · Certified

**Hypotheses.** S-finite measures on the two spaces. The real L² space for the second measure is second countable.

**Conclusion.** The section map is a real linear isometry from real L² of the product into Bochner L² of the first factor with real L² fibre. It is represented almost everywhere by the fibre sections of the original representative.

**Formal proof.** Prove measurability through the fibre L² distances and obtain the norm identity by Tonelli. Fubini transfers equality almost everywhere and pointwise linearity to the two quotient spaces.

**Scope.** The isometry supplies the section realization. Surjectivity is a separate statement.

Lean declaration `DufetelleMath.MeasureTheory.productL2SectionLinearIsometry_ae`
after `import Foundations.MeasureTheory.ProductL2SectionIsometry`. [Lean source](../Foundations/MeasureTheory/ProductL2SectionIsometry.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Simultaneous strong convergence of density roots

`dfm.measure.all-density-roots` · Level B · Certified

**Hypotheses.** Take nonnegative measurable integrable densities with L¹ convergence, and fix any real exponent r ≥ 1.

**Conclusion.** The rth roots belong to Lʳ and converge strongly in Lʳ along the same sequence.

**Formal proof.** Apply the scalar root power inequality and integrate it against the common measure.

**Scope.** Gradient convergence uses a separate weak derivative or dissipation argument.

Lean declaration `DufetelleMath.MeasureTheory.density_root_strong_convergence`
after `import Foundations.MeasureTheory.DensityRoots`. [Lean source](../Foundations/MeasureTheory/DensityRoots.lean)

This result was already indexed in release 1.0.0.

### Strong convergence of weighted products

`dfm.measure.weighted-l1-products` · Level B · Certified

**Hypotheses.** Nonnegative integrable densities converge both almost everywhere and in L¹. The multipliers converge almost everywhere, and their powers of order s > 1 have a uniform weighted integral bound.

**Conclusion.** The limit product is integrable and the products converge strongly in L¹.

**Formal proof.** Split each multiplier at a finite level, use strong density convergence on the bounded term and use the s-moment for uniform tails.

**Scope.** Density convergence alone gives no uniform control for unbounded multipliers.

Lean declaration `DufetelleMath.MeasureTheory.weighted_products_L1`
after `import Foundations.MeasureTheory.WeightedProducts`. [Lean source](../Foundations/MeasureTheory/WeightedProducts.lean)

This result was already indexed in release 1.0.0.


## Probability

### Crossing budget with reserved conditional Gaussian noise

`dfm.probability.reserved-gaussian-crossing-budget` · Level A · Certified

**Hypotheses.** Conditioning data fix the Gaussian density, band radius and nonnegative weight. The crossing event is contained in the band.

**Conclusion.** The weighted crossing integral is bounded by the expectation of the band width times the Gaussian density ceiling and the weight.

**Formal proof.** Bound the density by its Gaussian maximum and integrate the band length before the outer expectation.

**Scope.** The conditional Gaussian law and the pathwise band containment must be established for the model.

Lean declaration `DufetelleMath.Probability.reservedGaussianNoise_crossing_lintegral_le`
after `import Foundations.Probability.ReservedNoiseKinkBound`. [Lean source](../Foundations/Probability/ReservedNoiseKinkBound.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact gamma Hardy constants on the interior test core

`dfm.probability.gamma-factor-hardy-core` · Level A · Certified

**Hypotheses.** The gamma shape is greater than one, the rate is positive, and the smooth test has compact support in the strictly positive half-line.

**Conclusion.** The integrals weighted by the factor and its inverse are controlled by the mass and gradient energy with the explicit gamma Hardy constants.

**Formal proof.** Integrate the two gamma current identities by parts against the squared test. Apply Young inequalities with the rate and the shape minus one as the two positive divisors.

**Scope.** The stated result is for the compactly supported test core. The noncompact linearized CIR operator also needs the graph closure, coefficient commutators and inversion.

Lean declaration `DufetelleMath.Probability.gammaPDFReal_hardy_interior_core`
after `import Foundations.Probability.GammaHardy`. [Lean source](../Foundations/Probability/GammaHardy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Independent Gaussian reserve from a terminal projection

`dfm.probability.gaussian-terminal-projection` · Level A · Certified

**Hypotheses.** The process is jointly Gaussian and its reserved coordinate is centered with strictly positive variance.

**Conclusion.** The normalized coordinate is standard normal and independent of the entire process after subtracting its covariance projection.

**Formal proof.** Subtract the exact covariance multiple in each finite projection and apply Gaussian independence at zero cross-covariance.

**Scope.** The underlying family is assumed jointly Gaussian.

Lean declaration `DufetelleMath.Probability.gaussian_terminal_projection_independent`
after `import Foundations.Probability.GaussianTerminalProjection`. [Lean source](../Foundations/Probability/GaussianTerminalProjection.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Inverse occupation moments above the critical exponent

`dfm.probability.inverse-occupation-moment-interpolation` · Level A · Certified

**Hypotheses.** The nonnegative factor integrand is jointly measurable, its first-power occupation has all finite moments, and an occupation of order p greater than one has a first moment.

**Conclusion.** For each finite probabilistic moment order there is a power strictly between one and p whose occupation has that moment.

**Formal proof.** Apply Hölder to the time integral, then Cauchy–Schwarz in probability with a mixing exponent chosen for the available first moment.

**Scope.** The statement uses supplied moment budgets rather than a particular diffusion construction.

Lean declaration `DufetelleMath.Probability.exists_inverseOccupation_power_with_moment`
after `import Foundations.Probability.InverseOccupationInterpolation`. [Lean source](../Foundations/Probability/InverseOccupationInterpolation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Martingale criterion by a Lyapunov bound under stopped densities

`dfm.probability.stopped-density-lyapunov-martingale` · Level A · Certified

**Hypotheses.** A nonnegative local martingale has integrable slices. Each normalized density agrees with the current slice off its exit event. The exit events eventually disappear almost surely. The Lyapunov function grows at least linearly with the exit level and has a uniform expectation under the stopped densities.

**Conclusion.** The local martingale is a martingale. At a fixed time the stopped density mass on the n-th exit event is bounded by the Lyapunov expectation bound divided by n+1.

**Formal proof.** Integrate the Lyapunov lower bound on each exit event and use positivity to extend to the whole space. The mass of exits tends to zero, so dominated convergence on their complements gives constant expectations. Apply the nonnegative local martingale upgrade.

**Scope.** The stopped densities and the tilted Lyapunov expectations are supplied. The theorem needs no model-specific change of measure.

Lean declaration `DufetelleMath.Probability.martingale_of_stopped_density_lyapunov`
after `import Foundations.Probability.StoppedDensityMartingale`. [Lean source](../Foundations/Probability/StoppedDensityMartingale.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Calibration by a positive measurable conditional moment

`dfm.probability.conditional-calibration` · Level B · Certified

**Hypotheses.** Use the density, measurable weight and fibre measures of the conditional-moment construction. The price and weighted fibre masses determine the quotient where its denominator is valid.

**Conclusion.** The quotient density is integrable and nonnegative. It has exactly the original mass on almost every fibre and in the full product measure.

**Formal proof.** Integrate fibre by fibre, identify the ratio on positive-mass fibres, and use the zero-mass convention on the remaining fibres.

**Scope.** The assertion is a measure identity. It leaves freedom to choose versions on null fibres.

Lean declaration `DufetelleMath.Probability.completed_conditional_moment_calibration`
after `import Foundations.MeasureTheory.BorelCompletedCalibration`. [Lean source](../Foundations/MeasureTheory/BorelCompletedCalibration.lean)

This result was already indexed in release 1.0.0.

### Continuous-path tightness from fourth moments

`dfm.probability.path-tightness-fourth-moment` · Level B · Certified

**Hypotheses.** Supply probability laws on the continuous path space, an initial-value moment bound, and the uniform fourth-moment increment estimate in the signature.

**Conclusion.** The family of path laws is tight in the continuous-path topology.

**Formal proof.** Control increments on finite grids and extract compact sets with a common modulus and bounded initial values.

**Scope.** An increment estimate alone leaves the initial-value distributions uncontrolled.

Lean declaration `DufetelleMath.Probability.continuous_path_tightness_of_fourth_moment`
after `import Foundations.Probability.ContinuousPathTightness`. [Lean source](../Foundations/Probability/ContinuousPathTightness.lean)

This result was already indexed in release 1.0.0.


## Stochastic calculus

### Product martingale of finite-energy Itô integrals against a Brownian pair

`dfm.stochastic.orthogonal-finite-energy-ito-integrals` · Level A · Certified

**Hypotheses.** The joint increments have centered Gaussian product laws and are independent of the past. Both integrals are adapted versions in the finite-energy completion.

**Conclusion.** The product of the two Itô integrals is a martingale in the same filtration.

**Formal proof.** Derive the driver product martingale from its conditional increments. Apply the compensated product identity to the two elementary integrals on each common grid. Pass twice from square-integrable integrals to their integrable products.

**Scope.** The statement applies to the uniform-grid finite-energy completion on a finite deterministic horizon.

Lean declaration `LSV.OriginalLSVCoefficientValues.IsFiniteEnergyItoIntegral.product_martingale_of_brownian_pair`
after `import LSV.OrthogonalFiniteEnergyIto`. [Lean source](../LSV/OrthogonalFiniteEnergyIto.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Brownian restart at a deterministic time

`dfm.stochastic.brownian-restart` · Level B · Certified

**Hypotheses.** Given finite-horizon Brownian motion and a deterministic r ∈ [0,T], shift time by r and use the shifted filtration.

**Conclusion.** The increments after r, based at zero, form a Brownian motion on [0,T−r].

**Formal proof.** Translate increment laws and past independence, then transfer adaptedness and path continuity.

**Scope.** The statement concerns deterministic r. Certified stochastic integral restart uses additional integral data.

Lean declaration `DufetelleMath.StochasticCalculus.brownian_restart`
after `import DufetelleMath.StochasticCalculus.DeterministicRestart`. [Lean source](../DufetelleMath/StochasticCalculus/DeterministicRestart.lean)

[Compiled application](../Examples/DisciplinaryProbability.lean)

### Deterministic restart of a local Itô integral

`dfm.stochastic.local-ito-restart` · Level B · Certified

**Hypotheses.** Start with a genuine local unit-clock Itô integral, the Brownian and completion data in the signature, and a deterministic time inside the horizon.

**Conclusion.** The post-restart displacement is the local Itô integral of the shifted integrand with respect to the restarted Brownian motion.

**Formal proof.** Shift the filtration and stopping times, transport the squared-integrand clock, and reidentify the restarted integral via its martingale and bracket properties.

**Scope.** The certificate belongs to the given integral. A general optional-time restart requires a separate result.

Lean declaration `LSV.OriginalLSVCoefficientValues.IsContinuousLocalUnitClockItoIntegral.restart`
after `import LSV.StrongExistence.LocalItoRestart`. [Lean source](../LSV/StrongExistence/LocalItoRestart.lean)


## Stochastic differential equations

### Pathwise uniqueness in the strictly positive CIR class

`dfm.sde.cir-pathwise-uniqueness` · Level B · Certified

**Hypotheses.** Both continuous adapted factor paths are positive throughout the finite horizon, share initial value and Brownian driver, and satisfy the two genuine local Itô equations for the same linear mean-reverting drift and square-root diffusion.

**Conclusion.** The paths are indistinguishable as continuous functions on the horizon.

**Formal proof.** Stop both paths on the same compact positive interval and on common integrability stops, compare under local Lipschitz coefficients, and use positivity and continuity to exhaust the horizon.

**Scope.** Positivity is an input to this comparison. The theorem does not show existence or boundary inaccessibility from arbitrary initial data.

Lean declaration `LSV.OriginalLSVCoefficientValues.cir_positive_pathwise_unique`
after `import LSV.StrongExistence.CIRFactorIto`. [Lean source](../LSV/StrongExistence/CIRFactorIto.lean)


## Partial differential equations

### Bounded periodic LSV tangent inverse at the physical reference

`dfm.pde.periodic-lsv-tangent-inverse` · Level A · Certified

**Hypotheses.** The positive unit-periodic reference has jointly continuous primitive spatial jets through order s+2, strictly interior correlation bounded uniformly, and a conditional density bounded below with bounded time derivative.

**Conclusion.** The physical zero-trace tangent operator is a bounded isomorphism from the higher parabolic graph to Bochner L² in spatial order s.

**Formal proof.** Normalize each reference fibre by its price marginal. This preserves the tangent currents and gives a path with a constant reference marginal. Uniform energy and commutator bounds extend the constant diffusion inverse by continuation.

**Scope.** The endpoint estimate concerns the linearized periodic equation. Explicit numerical bounds in the norms of Appendix A require additional coefficient estimates.

Lean declaration `DufetelleMath.MathematicalFinance.exists_interpolatedTangentHigherPhysicalOperator_endpoint_inverse_bound`
after `import DufetelleMath.MathematicalFinance.TangentHigherConditionalEndpoint`. [Lean source](../DufetelleMath/MathematicalFinance/TangentHigherConditionalEndpoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Cauchy bounds for the periodic source in the state and data sum norm

`dfm.pde.periodic-lsv-source-state-data-sum-bounds` · Level A · Certified

**Hypotheses.** Use the renormalized periodic state graph, five continuous coefficient paths in their scaled sum norm, and the finite-radius inequalities of Section 5.

**Conclusion.** The source is analytic on the open sum-norm ball and satisfies the same Cauchy constants on the closed half-ball.

**Formal proof.** The state projection is contractive, and the coefficient norms are scaled by the continuous path inclusion constant. The joint embedding into the six increments is contractive. Compose the analytic source and its iterated derivatives with that embedding.

**Scope.** The coefficient coordinates are continuous paths on the unit torus.

Lean declaration `DufetelleMath.MathematicalFinance.analyticOnNhd_and_cauchy_periodicSourceOnContinuousData`
after `import DufetelleMath.MathematicalFinance.PeriodicSourceSumNorm`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicSourceSumNorm.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Cauchy bounds for the real periodic source derivatives

`dfm.pde.periodic-lsv-real-source-cauchy-bounds` · Level A · Certified

**Hypotheses.** Use the finite-radius bounds of Section 5 and a positive derivative order on the closed half-ball.

**Conclusion.** The real operator norm in each positive order j is at most (2j/R)^j M_N.

**Formal proof.** Apply the complex Cauchy estimate to the bounded periodic extension. Show agreement with the real source by functoriality of the binomial sums and ring inverse along the real embedding. Transport the bound by restriction of scalars and the isometric embeddings.

**Scope.** The estimate is stated on the six field increments.

Lean declaration `DufetelleMath.MathematicalFinance.norm_iteratedFDeriv_periodicPhysicalNonlinearSourceOnIncrements_le`
after `import DufetelleMath.MathematicalFinance.PeriodicNonlinearSourceComplex`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicNonlinearSourceComplex.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Closed scalar price flux remainder at higher Sobolev order

`dfm.pde.periodic-lsv-appendix-scalar-closed-flux-remainder` · Level A · Certified

**Hypotheses.** Use the unit periodic higher Sobolev graph and uniform jet bounds on half the local variance and on half the sum of that variance and its price derivative.

**Conclusion.** The difference between the full scalar flux test and the principal test is bounded by the coefficient-only Leibniz budget times the quadratic state and gradient norms.

**Formal proof.** Expand each derivative of the scalar current. Only the leading derivative of the state contributes to the principal test. Bound the other terms in L2, sum the gradient pairings and use continuity and density on the closed graph.

**Scope.** The bound supplies the flux error term in the scalar energy inequality. The principal coercivity uses the condition that the state is a lifted price marginal.

Lean declaration `DufetelleMath.MathematicalFinance.abs_tangentAppendixClosedScalarFluxTest_sub_principal_le`
after `import DufetelleMath.MathematicalFinance.TangentAppendixScalarFlux`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixScalarFlux.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Contractive fibre projection in the periodic Sobolev time algebra

`dfm.pde.periodic-lsv-time-algebra-fibre-projection` · Level A · Certified

**Hypotheses.** Use the unit-periodic Sobolev time graph, with the value and continuous trace identified by spatial restriction.

**Conclusion.** Lifted fibre averaging acts on the time graph and has norm at most one in the renormalized norm.

**Formal proof.** The spatial projections commute with restriction. They define substitutions on both graph coordinates. Their operator norm bounds give contractions of the supremum and Bochner norms.

**Scope.** The result concerns the lifted marginal on the unit torus.

Lean declaration `DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra.norm_fibreProjection_le`
after `import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeOperators`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicSobolevTimeOperators.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Density differential of the four-term periodic source

`dfm.pde.periodic-lsv-state-source-differential` · Level A · Certified

**Hypotheses.** Use the periodic real time algebra and vary only the density at the reference.

**Conclusion.** The density derivative has the diagonal correction u minus p times the relative moment variation and the mixed correction with half that factor.

**Formal proof.** Extract the first coefficient of the binomial and alternating geometric series, then differentiate the four products and apply the spatial source maps.

**Scope.** The operator is expressed in the time algebra before identification with the closed physical tangent of Appendix A.

Lean declaration `DufetelleMath.MathematicalFinance.fderiv_periodicPhysicalNonlinearSource_state_apply`
after `import DufetelleMath.MathematicalFinance.PeriodicNonlinearSourceDerivative`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicNonlinearSourceDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Energy-class criteria for periodic calibrated entropy admissibility

`dfm.pde.energy-class-entropy` · Level A · Certified

**Hypotheses.** Use the documented periodic weak energy class, original coefficients on the closed cylinder, the scalar elliptic assumptions and the density and current integrability in the signature.

**Conclusion.** The same density and conditional moment satisfy the periodic conditional entropy identity with the original initial trace, and hence the entropy admissibility predicate.

**Formal proof.** Identify the scalar marginal and weak log-moment score, construct the divergence current and apply the weak chain and energy identities with the original trace. Use the resulting identity to derive admissibility.

**Scope.** The estimates concern periodic energy-class solutions satisfying those hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.energy_class_entropy_admissibility`
after `import LSV.StrongExistence.EnergyEntropyAdmissibility`. [Lean source](../LSV/StrongExistence/EnergyEntropyAdmissibility.lean)

[Related Lean applications](../AI/Domains/PDE.md)

### Entropy admissibility of selected periodic Fourier limits

`dfm.pde.fourier-entropy-admissibility` · Level A · Certified

**Hypotheses.** Use the selected finite-density sequence with the common Fourier limit and the comparison budgets stated in the theorem. The conditional fields and initial trace belong to that same limit.

**Conclusion.** The selected limit satisfies the periodic entropy admissibility bounds, with the density, weak derivatives of its square root, entropy control and the initial entropy term.

**Formal proof.** Use time quadrature at the initial endpoint, extract signed fields on the same subsequence, identify them on positive densities and use lower semicontinuity for the quadratic entropy production.

**Scope.** Claims about a different approximation class or subsequence require a separate consistency argument.

Lean declaration `DufetelleMath.MathematicalFinance.fourier_limit_entropy_admissibility`
after `import LSV.Periodic.Entropy.FourierAdmissibility`. [Lean source](../LSV/Periodic/Entropy/FourierAdmissibility.lean)

[Related Lean applications](../AI/Domains/PDE.md)

### Exact square-root density energy for a Gaussian point start

`dfm.pde.gaussian-point-start-energy` · Level A · Certified

**Hypotheses.** The scalar log-price has positive constant variance a and starts at a point. The observation time t is strictly positive.

**Conclusion.** The spatial integral of the squared derivative of the square-root density is 1/(4 a t).

**Formal proof.** Differentiate the square root of the Gaussian density and integrate its centered square using the Gaussian variance identity.

**Scope.** The result applies to the scalar Gaussian case. The reciprocal-in-time energy then fails to be integrable at zero.

Lean declaration `DufetelleMath.MathematicalFinance.integral_sq_deriv_sqrt_pointStartGaussianDensity`
after `import DufetelleMath.MathematicalFinance.PointStartGaussianScore`. [Lean source](../DufetelleMath/MathematicalFinance/PointStartGaussianScore.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit Appendix A energy rate budget on the closed spatial graph

`dfm.pde.periodic-lsv-appendix-closed-energy-rate` · Level A · Certified

**Hypotheses.** Use a zero-marginal state at Sobolev order s+2, a source at order s, the physical coefficient bounds and a bound on the time derivative of the weight.

**Conclusion.** The closed spatial rate divided by two plus g0 times the squared gradient norm is controlled by K times the same quadratic state, gradient and source expression as on smooth fields.

**Formal proof.** At top order move one source derivative onto the weighted state. Extend the smooth source bound by joint continuity, bound the weight-rate term and combine these estimates with the closed flux error and principal coercivity.

**Scope.** The spatial rate expression must be identified with the derivative of the closed parabolic trajectory energy to apply the time-integrated Appendix A bounds.

Lean declaration `DufetelleMath.MathematicalFinance.tangent_appendix_closed_energyRate_le`
after `import DufetelleMath.MathematicalFinance.TangentAppendixClosedEnergyRate`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixClosedEnergyRate.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit Appendix A weighted energy budget for the smooth periodic LSV tangent

`dfm.pde.periodic-lsv-appendix-weighted-energy-budget` · Level A · Certified

**Hypotheses.** Use the unit-periodic physical tangent and a smooth periodic zero-marginal state at order s+1. Supply bounds on the reference coefficients, weight and its derivatives, and the flux coefficient jets.

**Conclusion.** One half of the weighted energy rate plus the Appendix A dissipation coefficient times the squared gradient norm is controlled by its displayed coefficient K and the quadratic state, gradient, and source norms.

**Formal proof.** Use the physical principal and weighted test bounds, move one top-order derivative of the source onto its periodic test, and bound the time derivative of the weight by the state norm. A companion theorem identifies this rate with the actual smooth energy derivative.

**Scope.** The result is stated on the smooth periodic core. The uniform time integration uses a supplied differential bound along the path.

Lean declaration `DufetelleMath.MathematicalFinance.tangent_appendix_energyRate_le`
after `import DufetelleMath.MathematicalFinance.TangentAppendixWeightedEnergy`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixWeightedEnergy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit Fourier Sobolev bound for the homogeneous periodic tangent inverse

`dfm.pde.periodic-homogeneous-inverse-spectral-bound` · Level A · Certified

**Hypotheses.** Use the unit-periodic homogeneous LSV reference on a nonnegative time interval and a higher periodic parabolic graph trajectory with zero initial trace. The norm rescaling factor KZ is nonnegative.

**Conclusion.** The spatial Bochner norm, uniform intermediate trace norm and time-derivative norm are bounded in their Fourier Sobolev sum by the source norm times KZ times (C plus square root of C) plus square root of (1 plus the inverse square of 2 pi), where C is the maximum of the time horizon and 2 plus 2 divided by (2 pi) squared.

**Formal proof.** Test both graph coordinates against Fourier characters. Volterra uniqueness identifies the coefficients with the forced modal equations. Sum the exact modal energy budgets with Sobolev weights, including the zero mode. A Parseval comparison proves the source spectral sum is finite.

**Scope.** The constant is stated in Fourier Sobolev norms for the homogeneous unit torus.

Lean declaration `DufetelleMath.MathematicalFinance.periodicHigherHomogeneousDiffusion_spectral_sum_norm_bound`
after `import DufetelleMath.MathematicalFinance.PeriodicHomogeneousInverseBound`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicHomogeneousInverseBound.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit Sobolev budget for the summed periodic LSV flux remainders

`dfm.pde.periodic-lsv-summed-flux-remainder-bound` · Level A · Certified

**Hypotheses.** Use the physical currents on the unit torus and a smooth periodic input. Supply nonnegative uniform bounds on the mixed coefficient jets through total order s.

**Conclusion.** The sum of the L2 norms of the two current remainders over every multiindex through s is bounded by the coefficient-only finite sum R_s times the order-s Sobolev graph norm.

**Formal proof.** The leading derivatives cancel in the local and fibre commutators. The remaining input derivatives have total order at most s, so their norms are bounded by the Sobolev graph norm. The resulting coefficient-only bounds add over both currents and all multiindices.

**Scope.** The flux remainder bound is stated on the smooth periodic core in the maximum derivative graph norm.

Lean declaration `DufetelleMath.MathematicalFinance.lpNorm_tangentPhysicalFlux_remainders_sum_le`
after `import DufetelleMath.MathematicalFinance.TangentPhysicalFluxRemainders`. [Lean source](../DufetelleMath/MathematicalFinance/TangentPhysicalFluxRemainders.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit conversion of the Appendix A energy bounds into Sobolev graph bounds

`dfm.pde.periodic-lsv-appendix-graph-bounds` · Level A · Certified

**Hypotheses.** Use a smooth periodic path with the supplied state and integrated gradient budgets and continuity of the indicated norms on the time interval.

**Conclusion.** The squared graph trace bound has coefficient P times S. The integrated strong value bound has coefficient T times P times S plus L times one plus T times P times S divided by g0.

**Formal proof.** Each jet coordinate is bounded by the quadratic state or gradient norm. The next Sobolev order is the maximum of the lower order and the two derivative norms. Integrate its square and apply the two energy budgets.

**Scope.** The conversion is on the smooth path. A separate conditional graph theorem combines the value and trace budgets with the physical time derivative coefficient.

Lean declaration `DufetelleMath.MathematicalFinance.tangentAppendix_graph_bounds_of_energy`
after `import DufetelleMath.MathematicalFinance.TangentAppendixGraphComparison`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixGraphComparison.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit higher parabolic bound for the lifted scalar price component

`dfm.pde.periodic-lsv-appendix-scalar-marginal-bound` · Level A · Certified

**Hypotheses.** Use the lifted scalar equation on the zero-trace time graph with uniform positive local variance and uniform spatial jet bounds for the scalar current and generator.

**Conclusion.** The sum of the three higher graph norms is bounded by the scalar source norm times the explicit Appendix A constant obtained from the unweighted rate budget.

**Formal proof.** Combine the principal horizontal coercivity, the scalar Leibniz remainder and the weak source estimate. Integrate the exact unweighted energy primitive and use the explicit variance multiplier bound for the weak time derivative.

**Scope.** The full two-component estimate combines this scalar bound with the weighted estimate on the zero-marginal component.

Lean declaration `DufetelleMath.MathematicalFinance.tangentAppendixClosedScalarGraph_strong_bound`
after `import DufetelleMath.MathematicalFinance.TangentAppendixScalarBound`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixScalarBound.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit higher parabolic bound on the physical zero-marginal graph

`dfm.pde.periodic-lsv-appendix-closed-zero-marginal-bound` · Level A · Certified

**Hypotheses.** Use the physical closed higher time graph on the unit torus with zero marginal and zero initial trace. Supply uniform physical coefficient and jet bounds, strict correlation and ellipticity bounds, and a bounded continuous derivative of the inverse-density weight on the time interior.

**Conclusion.** The squared trace and value obey the explicit Appendix A constants C_t and C_u times the squared norm of the physical source. The sum of the three graph norms is bounded by the source norm times 1 + (1+K_L) sqrt(C_u) + sqrt(C_t).

**Formal proof.** Identify the physical source with the spatial form plus the weak time derivative almost everywhere, apply the closed weighted rate inequality with uniform coefficients, and integrate the exact closed energy primitive. Use the spatial generator bound for the time derivative.

**Scope.** The bound concerns the zero-marginal component. The quantitative estimate for arbitrary marginals also uses the lifted scalar price equation.

Lean declaration `DufetelleMath.MathematicalFinance.tangentAppendixClosedGraph_physical_strong_bound`
after `import DufetelleMath.MathematicalFinance.TangentAppendixClosedGraphBound`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixClosedGraphBound.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit mixed commutator bound for separated periodic fibre kernels

`dfm.pde.periodic-lsv-mixed-fibre-commutator-bound` · Level A · Certified

**Hypotheses.** Use smooth fields on the unit cell with periodic inner coefficient and input. Supply uniform bounds for the coefficient jets through the prescribed mixed derivative order.

**Conclusion.** The L2 norm of the mixed derivative commutator is at most an explicit sum of products of coefficient bounds and L2 norms of strictly lower order price derivatives of the input.

**Formal proof.** The factor derivative on the integrated input transfers to the inner coefficient by periodic integration by parts. The outer factor derivatives differentiate the outer coefficient. Price differentiation uses the binomial expansion with its leading term removed, followed by contractivity of the normalized fibre integral.

**Scope.** The bound concerns a single separated kernel. It applies before summing the physical currents.

Lean declaration `DufetelleMath.MathematicalFinance.lpNorm_tangentFibreOperator_mixedCommutator_le`
after `import DufetelleMath.MathematicalFinance.TangentMixedFluxCommutators`. [Lean source](../DufetelleMath/MathematicalFinance/TangentMixedFluxCommutators.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit mixed remainder bound for the periodic LSV price current

`dfm.pde.periodic-lsv-price-current-remainder-bound` · Level A · Certified

**Hypotheses.** Use the physical price current on the unit torus and a smooth periodic input. Supply uniform bounds on the mixed derivatives of its coefficient fields through the prescribed orders.

**Conclusion.** The L2 norm of the differentiated price current minus the principal current applied to the differentiated input is bounded by the sum of six explicit local and separated-kernel budgets.

**Formal proof.** Expand the physical current into three leading terms and three lower-order terms. Apply the local and fibre mixed commutator bounds to the leading terms and the differentiated multiplier and fibre bounds to the remaining terms.

**Scope.** The bound concerns a single multiindex. It uses L2 norms of the indicated input derivatives.

Lean declaration `DufetelleMath.MathematicalFinance.lpNorm_tangentPriceCurrent_remainder_le`
after `import DufetelleMath.MathematicalFinance.TangentPhysicalFluxRemainders`. [Lean source](../DufetelleMath/MathematicalFinance/TangentPhysicalFluxRemainders.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit operator-norm bound for the homogeneous periodic graph inverse

`dfm.pde.periodic-homogeneous-inverse-graph-bound` · Level A · Certified

**Hypotheses.** Use the unit-periodic homogeneous LSV reference on a nonnegative time interval and any integer Sobolev order.

**Conclusion.** The higher periodic parabolic operator is invertible. Its inverse operator norm is bounded by the Fourier Sobolev estimate with KZ equal to one, multiplied by (s+3) times the square root of 3 to the power s+1.

**Formal proof.** Each derivative coordinate is controlled by the weighted Fourier sum. Integration of the squared maximum derivative norm costs at most the number of coordinates, bounded by the square of the order plus one. The bound includes the continuous intermediate trace, gives injectivity, and combines with the known Fourier surjectivity.

**Scope.** The bound concerns the homogeneous unit torus and uses conservative norm comparison constants.

Lean declaration `DufetelleMath.MathematicalFinance.periodicHigherHomogeneousDiffusion_inverse_opNorm_bound`
after `import DufetelleMath.MathematicalFinance.PeriodicHomogeneousGraphBound`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicHomogeneousGraphBound.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit principal coercivity on the closed zero-marginal Sobolev graph

`dfm.pde.periodic-lsv-appendix-closed-principal-coercivity` · Level A · Certified

**Hypotheses.** Use the unit-periodic higher Sobolev graph, a zero-marginal state and the physical fibre coefficient bounds of Appendix A.

**Conclusion.** The same explicit coefficient g0 controls the closed quadratic gradient norm by the closed weighted principal pairing and the lower-order mixed term.

**Formal proof.** The bounded principal flux acts on each pair of L2 derivative coordinates and agrees with the physical smooth flux. Both sides are continuous. Subtract the fibre average from smooth approximants and use the smooth coercivity on the resulting dense zero-marginal core.

**Scope.** The result is a spatial coercivity estimate. The full parabolic balance also contains the differentiated current remainders and source tests.

Lean declaration `DufetelleMath.MathematicalFinance.tangent_appendix_closed_principal_coercivity`
after `import DufetelleMath.MathematicalFinance.TangentAppendixClosedPrincipal`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixClosedPrincipal.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit principal flux norm for periodic LSV

`dfm.pde.periodic-lsv-principal-flux-bound` · Level A · Certified

**Hypotheses.** Use the physical LSV coefficient fields on the unit cell. The input is any square-integrable pair of spatial gradients.

**Conclusion.** The operator norm in the maximum pair norm is at most the uniform norm of am/2 times one plus the product of the uniform norms of pi and m, plus the uniform norms of C and eta squared over two.

**Formal proof.** The normalized fibre mean is contractive in L2. Each multiplication is bounded by the uniform norm of its coefficient. On smooth fields with zero price marginal the physical moment kernel gives the same principal flux.

**Scope.** The bound concerns the principal part of the current in the maximum pair norm on the unit cell.

Lean declaration `DufetelleMath.MathematicalFinance.norm_periodicPhysicalPrincipalFlux_le`
after `import DufetelleMath.MathematicalFinance.TangentPrincipalFluxBudget`. [Lean source](../DufetelleMath/MathematicalFinance/TangentPrincipalFluxBudget.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit temporal derivative bound for the higher periodic LSV graph

`dfm.pde.periodic-lsv-time-derivative-bound` · Level A · Certified

**Hypotheses.** Use the physical unit-periodic operator path with continuous primitive jets. Supply uniform bounds for the spatial derivatives through order s+2 of the six scalar coefficient fields.

**Conclusion.** The L2 in time norm of the time derivative in H^s is at most the source norm plus the explicit polynomial K_L in the coefficient bounds times the L2 in time norm of the value in H^(s+2).

**Formal proof.** Leibniz bounds each coefficient multiplier by 2^(s+2) times its jet bound. Estimate each current using fibre projection, then both divergence terms. Apply the induced operator path to the Bochner value and use the parabolic graph equation.

**Scope.** The bound uses the maximum derivative graph norms on the unit torus.

Lean declaration `DufetelleMath.MathematicalFinance.tangentHigherPhysical_timeDerivative_norm_le_of_jet_bounds`
after `import DufetelleMath.MathematicalFinance.TangentHigherPhysicalBudgets`. [Lean source](../DufetelleMath/MathematicalFinance/TangentHigherPhysicalBudgets.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit weighted flux error on the closed zero-marginal Sobolev graph

`dfm.pde.periodic-lsv-appendix-closed-flux-error` · Level A · Certified

**Hypotheses.** Use a zero-marginal order-s+2 periodic Sobolev jet, coefficient jets through order s+1, and bounds on the physical weight and its two first spatial derivatives.

**Conclusion.** The absolute difference of the full and principal weighted current tests is at most W A (2 P0 D + Rk A) + W Rk A D with the same quadratic norms and coefficient budgets as on the smooth core.

**Formal proof.** Apply the product rule to each weighted coordinate and identify the bounded higher current pair on smooth jets. Pass the smooth coefficient bound to the closed zero-marginal graph by continuity and density.

**Scope.** The estimate contains the two spatial currents. The parabolic energy identity also needs the time-dependent weight and the weak source pairing.

Lean declaration `DufetelleMath.MathematicalFinance.tangent_appendix_closed_flux_error_le`
after `import DufetelleMath.MathematicalFinance.TangentAppendixClosedFluxTest`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixClosedFluxTest.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit weighted flux test error for the higher periodic LSV tangent

`dfm.pde.periodic-lsv-appendix-weighted-flux-test-error` · Level A · Certified

**Hypotheses.** Use the physical tangent on the unit torus with a smooth periodic zero-marginal state, bounded weight and gradient, and the prescribed coefficient jet bounds.

**Conclusion.** The absolute sum of the weighted flux test errors is at most W A (2 P0 D + Rk A) + W Rk A D, using the quadratic state and gradient norms from Appendix A.

**Formal proof.** Test both product-rule terms by Cauchy-Schwarz, control principal currents with P0, and compare the Sobolev graph norm in the commutator estimate with the quadratic state norm before summing.

**Scope.** The bound concerns spatial tests on the smooth core.

Lean declaration `DufetelleMath.MathematicalFinance.abs_tangentAppendixTestFluxErrorSum_le`
after `import DufetelleMath.MathematicalFinance.TangentAppendixCurrentBudget`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixCurrentBudget.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Four bounded spatial operators for the periodic nonlinear source

`dfm.pde.periodic-lsv-time-algebra-source-operators` · Level A · Certified

**Hypotheses.** Use the renormalized real time graph on the unit torus and one of the four spatial operators in Section 5.

**Conclusion.** The operator applied to the strong value has Bochner source norm at most the renormalized time graph norm.

**Formal proof.** Differentiation and restriction lower the order of the stored jet and have norm at most one. Lift each bound to Bochner L2 and use the explicit norm scaling.

**Scope.** The bounds concern the spatial operators preceding the nonlinear coefficient estimates.

Lean declaration `DufetelleMath.MathematicalFinance.norm_periodicSobolevTimeSourceOperator_apply_le`
after `import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeOperators`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicSobolevTimeOperators.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Four source terms of the strong spatial tangent

`dfm.pde.periodic-lsv-spatial-tangent-source` · Level A · Certified

**Hypotheses.** Take six bounded multipliers on the unit-periodic Sobolev space of order s+2.

**Conclusion.** The spatial negative generator is the negative of the four source terms with the respective full and half conditional moment corrections.

**Formal proof.** Extend commutation of first derivatives with order restriction by density of smooth periodic functions, then expand the negative divergence of the currents.

**Scope.** The identity applies to each spatial form from order s+2 to order s.

Lean declaration `DufetelleMath.MathematicalFinance.tangentHigherSpatialOperatorFromMultipliers_source`
after `import DufetelleMath.MathematicalFinance.PeriodicTangentSourceSpatial`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicTangentSourceSpatial.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Fractional powers in the periodic real Sobolev time algebra

`dfm.pde.periodic-lsv-time-algebra-fractional-powers` · Level A · Certified

**Hypotheses.** Use the renormalized real periodic Sobolev time algebra at order s at least four.

**Conclusion.** The square-root and inverse-square-root factors have the exact binomial expansions on the open unit ball.

**Formal proof.** Instantiate the general Banach-algebra series. Addition of the exponents gives the multiplicative identities, and comparison of the nonconstant terms with the geometric series bounds the two factors on the half ball.

**Scope.** The construction is for the normalized perturbation of the unit and the real time algebra.

Lean declaration `DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra.fractionalPowers_hasFPowerSeriesOnBall`
after `import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeFractionalPowers`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicSobolevTimeFractionalPowers.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Holomorphic periodic source with its real reference bound

`dfm.pde.periodic-lsv-holomorphic-source-radius` · Level A · Certified

**Hypotheses.** Take the renormalized periodic time algebra and the four finite-radius bounds of Section 5, with real reference fields.

**Conclusion.** The projectively complexified source is analytic on the open ball of the six complex increments and is uniformly bounded there by the real reference expression M_N.

**Formal proof.** Extend the five contractive real maps without changing their norms. The four coefficient variations obey the same half-ball bounds. Combine their convergent power series with the polynomial operations and bounded Bochner maps.

**Scope.** The increment norm is the maximum of the six field norms.

Lean declaration `DufetelleMath.MathematicalFinance.analyticOnNhd_and_norm_periodicComplexNonlinearSourceOnIncrements`
after `import DufetelleMath.MathematicalFinance.PeriodicNonlinearSourceComplex`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicNonlinearSourceComplex.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Integrated higher weighted energy identity on the closed parabolic graph interior

`dfm.pde.periodic-lsv-appendix-closed-interior-energy-identity` · Level A · Certified

**Hypotheses.** Use a continuous intermediate Sobolev trace, the closed time primitive relation for a square-integrable weak derivative, and a bounded time derivative of the inverse conditional density in the supremum norm.

**Conclusion.** On each compact subinterval of positive interior times the energy increment is the integral of twice the tested weak derivative plus the quadratic term for the derivative of the weight.

**Formal proof.** Polarize the finite energy increment. Use the primitive relation and the Bochner translation limit for the state term, dominated convergence for the weight term, and continuity of the trace for the endpoint averages.

**Scope.** The identity is local to the time interior. Applying the explicit inverse constant also uses the physical weight regularity, endpoint limits and the scalar marginal estimate.

Lean declaration `DufetelleMath.MathematicalFinance.tangentAppendixClosedEnergy_interval_identity`
after `import DufetelleMath.MathematicalFinance.TangentAppendixClosedTimeIncrement`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixClosedTimeIncrement.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Limit of the polarized physical state term in the higher time energy

`dfm.pde.periodic-lsv-appendix-closed-time-state-limit` · Level A · Certified

**Hypotheses.** Use a continuous physical primitive path on the unit torus, a Bochner L2 state of spatial order s+2 and a Bochner L2 derivative field of order s.

**Conclusion.** The integrated backward mean of the derivative paired with the sum of the two states converges to twice the instantaneous weak derivative test in the physical weight.

**Formal proof.** Construct the bounded bilinear source form and prove continuity in the physical coefficients. Use time translations in Bochner L2 and a shrinking right average of the resulting pairings.

**Scope.** The limit covers the state increment. The interior identity combines it with the separately controlled time difference quotient of the weight.

Lean declaration `DufetelleMath.MathematicalFinance.tendsto_integral_tangentAppendixClosedSourceTest_polarized`
after `import DufetelleMath.MathematicalFinance.TangentAppendixClosedTimeIncrement`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixClosedTimeIncrement.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Moment kernel in the periodic density differential

`dfm.pde.periodic-lsv-state-moment-kernel` · Level A · Certified

**Hypotheses.** Use the real periodic time algebra with invertible reference marginal q and variance moment A.

**Conclusion.** The relative state variation of the factor moment equals the fibre average of the state increment multiplied by the kernel v/A minus 1/q.

**Formal proof.** Evaluate on each fibre and extract the inverse marginal and moment as constant factors. Use injectivity of evaluation on the time cylinder.

**Scope.** The identity is stated in the periodic time algebra.

Lean declaration `DufetelleMath.MathematicalFinance.periodicRelativeFactorMomentDerivative_eq_projection`
after `import DufetelleMath.MathematicalFinance.PeriodicTangentMoment`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicTangentMoment.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Nonlinear uniqueness for regular periodic calibrated densities

`dfm.pde.regular-common-marginal-uniqueness` · Level A · Certified

**Hypotheses.** Compare two solutions of the periodic forward equation with their own conditional moments and common initial density. Require zero correlation, smooth cylindrical price and factor coefficients, positive ellipticity, variance close to one with strictly positive coercivity constant, uniformly bounded L² conditional fibre densities, L² weak derivatives and the comparison solution’s stated L² budget for its essential spatial bound.

**Conclusion.** The densities agree almost everywhere and the narrowly continuous one-time law curves agree at every time including the initial trace.

**Formal proof.** Identify their common scalar marginal and weak derivative, differentiate the calibrated flux and subtract both forward equations with the same initial trace. Apply the zero-marginal coercive estimate inside the weak energy identity and close by Gronwall.

**Scope.** The result uses the periodic regular class and quantitative small oscillation. The path-law comparison needs stochastic reconstruction and law transport.

Lean declaration `DufetelleMath.MathematicalFinance.regular_common_marginal_uniqueness`
after `import LSV.Periodic.CommonMarginal.Uniqueness`. [Lean source](../LSV/Periodic/CommonMarginal/Uniqueness.lean)

[Related Lean applications](../LSV/StrongExistence/PeriodicUniquenessExample.lean)

### Periodic calibrated weak–strong uniqueness

`dfm.pde.periodic-weak-strong-uniqueness` · Level A · Certified

**Hypotheses.** Compare a periodic Fisher/entropy-admissible weak density with a positive classical comparator for the same smooth coefficients, elliptic price and variance bounds, |ρ|<1 and a common initial density. The weak equation uses the weak density’s actual conditional moment and original marginal.

**Conclusion.** The densities are equal almost everywhere and the associated one-time law curves are equal for all times.

**Formal proof.** Derive the common scalar marginal and its gradient from the weak equation, pair the weak entropy inequality with the classical equation, and use the relative entropy differential comparison with initial trace.

**Scope.** Admissibility is an explicit hypothesis. Some weak energy solutions and selected Fourier limits have separate admissibility theorems.

Lean declaration `DufetelleMath.MathematicalFinance.periodic_calibrated_weak_strong_uniqueness`
after `import LSV.Periodic.Entropy.WeakStrongUniqueness`. [Lean source](../LSV/Periodic/Entropy/WeakStrongUniqueness.lean)

[Related Lean applications](../AI/Domains/PDE.md)

### Physical Appendix A weighted energy on the closed periodic Sobolev graph

`dfm.pde.periodic-lsv-appendix-closed-physical-energy` · Level A · Certified

**Hypotheses.** Use the unit-periodic Sobolev graph and a physical reference whose conditional density is bounded above by P on the closed cell.

**Conclusion.** The squared quadratic state norm is at most P times the closed weighted energy, which agrees with the physical smooth energy on the dense smooth core.

**Formal proof.** The weight acts as a bounded multiplier on each L2 coordinate. On the cell it equals the inverse conditional density, so the pointwise density comparison gives the quadratic estimate after integration and summation.

**Scope.** The result concerns the spatial energy and does not impose a time evolution.

Lean declaration `DufetelleMath.MathematicalFinance.tangentAppendixClosedStateNorm_sq_le_physicalEnergy`
after `import DufetelleMath.MathematicalFinance.TangentAppendixClosedEnergy`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixClosedEnergy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical diagonal coefficient and positive root from normalized price factors

`dfm.pde.periodic-lsv-physical-price-coefficients` · Level A · Certified

**Hypotheses.** Use the unit-periodic real time algebra. Supply invertible reference variances, price marginal and factor moment, a reference square root, and the half-ball bounds for the relative increments. Assume the root is nonnegative at the evaluation point.

**Conclusion.** At the evaluation point the normalized coefficients equal the perturbed physical quotient with actual fibre integrals and its positive real square root.

**Formal proof.** The lifted fibre projection agrees with integration on the dense smooth core and extends by continuity. The relative denominator is a unit by the half-ball bound. Its algebraic transport gives the quotient, and the binomial identities give the square and its pointwise sign.

**Scope.** The result treats the real time algebra on the unit torus.

Lean declaration `DufetelleMath.MathematicalFinance.eval_periodicNormalizedPriceCoefficients_physical`
after `import DufetelleMath.MathematicalFinance.PeriodicPhysicalNonlinearSource`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicPhysicalNonlinearSource.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical periodic reference in the Sobolev time algebra

`dfm.pde.periodic-lsv-physical-reference-time-algebra` · Level A · Certified

**Hypotheses.** Take a unit-periodic physical reference with jointly continuous primitive jets through order s+2, with s at least four.

**Conclusion.** The primitive fields have their physical evaluations in the time algebra, the four reference divisors are units, and the positive root and state residual derivative realize the physical coefficients and parabolic tangent.

**Formal proof.** Embed the continuous paths of smooth jets and their reciprocal jets. Use fibre integration to identify the recalculated moments and coefficient fields. Apply the correspondence between scalar evaluation and the strong Bochner representative.

**Scope.** The residual identity concerns the state derivative at the reference.

Lean declaration `DufetelleMath.MathematicalFinance.exists_periodicParabolicResidual_state_eq_physical`
after `import DufetelleMath.MathematicalFinance.PeriodicPhysicalReference`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicPhysicalReference.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical principal coercivity with the explicit Appendix A coefficient

`dfm.pde.periodic-lsv-appendix-principal-coercivity` · Level A · Certified

**Hypotheses.** Use the unit-periodic physical LSV currents, a smooth periodic zero-marginal field, and upper and lower bounds on the indicated reference coefficients and inverse weight means.

**Conclusion.** The squared quadratic gradient norm times the explicit Appendix A coefficient g0 is bounded by the summed principal pairings plus the product of the mixed-derivative and normalized-factor bounds times the state and gradient norms.

**Formal proof.** Keep the signed correction in the centred principal fibre estimate. Integrate the factor derivative by parts and apply the separated fibre bound in L2. Sum the physical estimates with the Cauchy-Schwarz inequality over the mixed derivative indices.

**Scope.** The bound concerns the principal spatial pairings on the smooth zero-marginal core.

Lean declaration `DufetelleMath.MathematicalFinance.tangent_appendix_principal_torus_sum`
after `import DufetelleMath.MathematicalFinance.TangentAppendixPrincipal`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixPrincipal.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Pointwise positive fractional powers in the periodic time algebra

`dfm.pde.periodic-lsv-time-algebra-pointwise-fractional-powers` · Level A · Certified

**Hypotheses.** Use the renormalized real time algebra, a point of the time and spatial cell, and a perturbation strictly inside the unit ball.

**Conclusion.** Pointwise evaluation of the two algebra elements gives the positive real square root of one plus the perturbation and its reciprocal.

**Formal proof.** Each scalar evaluation is an algebra homomorphism. The Neumann criterion makes it contractive, including with a renormalized unit. Evaluation commutes with the convergent binomial series and the scalar series is the real power.

**Scope.** The result concerns the real periodic representative of a perturbation of the unit.

Lean declaration `DufetelleMath.MathematicalFinance.PeriodicSobolevTimeAlgebra.eval_fractionalPowers`
after `import DufetelleMath.MathematicalFinance.PeriodicSobolevTimeFractionalPowers`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicSobolevTimeFractionalPowers.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Polarized weighted energy increments of closed periodic Sobolev jets

`dfm.pde.periodic-lsv-appendix-closed-energy-increment` · Level A · Certified

**Hypotheses.** Take two states at the same order of the closed unit-periodic Sobolev graph and two bounded continuous real weights.

**Conclusion.** The energy difference is the previous-weight pairing of the sum and difference of the states plus the new state's quadratic form for the weight difference.

**Formal proof.** The bounded multiplier is symmetric in the real L2 pairing. Expand each derivative coordinate and cancel the two cross terms.

**Scope.** The companion source identity represents this pairing on strong state increments. A separate time limit is required to identify the derivative for an arbitrary closed parabolic graph trajectory.

Lean declaration `DufetelleMath.MathematicalFinance.tangentAppendixClosedEnergy_sub_eq_increment`
after `import DufetelleMath.MathematicalFinance.TangentAppendixClosedIncrements`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixClosedIncrements.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Real analyticity of the periodic source on the physical-data radius

`dfm.pde.periodic-lsv-real-source-analyticity` · Level A · Certified

**Hypotheses.** Use the renormalized real time algebra and the four finite-radius conditions of Section 5.

**Conclusion.** The four-term source is real analytic in the six simultaneous increments on their open ball.

**Formal proof.** The relative increments are analytic products and fibre projections. Their half-ball bounds allow composition with the inverse and fractional-power series. The four bounded spatial maps send the resulting analytic coefficient products to the Bochner source.

**Scope.** The theorem gives real analyticity on the ball for the maximum of the six increment norms.

Lean declaration `DufetelleMath.MathematicalFinance.analyticOnNhd_periodicPhysicalNonlinearSourceOnIncrements`
after `import DufetelleMath.MathematicalFinance.PeriodicNonlinearSourceAnalytic`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicNonlinearSourceAnalytic.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Reconstructed inverse bound in the Section 5 renormalized norm

`dfm.pde.periodic-lsv-appendix-inverse-renormalized-bound` · Level A · Certified

**Hypotheses.** Use the invertible higher operator on the unit torus with operator norm bounded by K, a scalar estimate with constant B_a and a zero-marginal estimate with constant B_u.

**Conclusion.** The Section 5 norm of the inverse applied to a source is bounded by the source norm times 4 times 2 to the power s+2, multiplied by B_a + B_u (1 + K B_a).

**Formal proof.** The higher trajectory and its continuous trace define an element of the Section 5 time algebra. Its scaling factor is at least one, so scaling the whole graph sum also bounds the separately added time derivative.

**Scope.** The result uses the common scaling factor of the unit-periodic Sobolev time algebra in DufetelleMath.

Lean declaration `DufetelleMath.MathematicalFinance.tangentAppendixClosedGraph_inverse_renormalized_bound_of_marginal`
after `import DufetelleMath.MathematicalFinance.TangentAppendixScalarBound`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixScalarBound.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Reconstruction of the higher inverse bound from the scalar marginal

`dfm.pde.periodic-lsv-appendix-inverse-marginal-reconstruction` · Level A · Certified

**Hypotheses.** Use the invertible higher operator on the unit torus with operator norm bounded by K. Supply the scalar bound B_a with the projected source and the complementary bound B_u on the kernel of the fibre projection.

**Conclusion.** The sum of the value, trace and derivative norms of the inverse applied to a source is bounded by the source norm times B_a + B_u (1 + K B_a).

**Formal proof.** Project the value graph onto the lifted price marginal. The source projection is contractive and the graph remainder has zero marginal. Bound its source by the original source norm plus the operator norm times the marginal graph norm.

**Scope.** Computing B_a for the physical higher scalar price equation requires its own energy estimate.

Lean declaration `DufetelleMath.MathematicalFinance.tangentAppendixClosedGraph_inverse_sum_bound_of_marginal`
after `import DufetelleMath.MathematicalFinance.TangentAppendixHigherMarginal`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixHigherMarginal.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Reference-data norm bound for the normalized periodic nonlinear source

`dfm.pde.periodic-lsv-normalized-nonlinear-source-bound` · Level A · Certified

**Hypotheses.** Use the renormalized real time algebra. Supply the four relative perturbations on the half ball and the four ordinary field increments of norm at most one.

**Conclusion.** The four-term normalized source obeys the reference-data bound M_N of Section 5 with spatial operator factor one in these norms.

**Formal proof.** Each relative price factor and fractional factor is bounded by the unit norm plus two. Use submultiplicativity, the four spatial operator estimates and the triangle inequality for the perturbed fields.

**Scope.** The relative half-ball conditions are hypotheses. The analytic estimate for derivatives also needs their connection with the physical data and the complex time graph.

Lean declaration `DufetelleMath.MathematicalFinance.norm_periodicNormalizedNonlinearSource_le_reference`
after `import DufetelleMath.MathematicalFinance.PeriodicNormalizedNonlinearSource`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicNormalizedNonlinearSource.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Relative entropy uniqueness for positive classical periodic solutions

`dfm.pde.periodic-classical-entropy-uniqueness` · Level A · Certified

**Hypotheses.** Use positive classical periodic calibrated solution records for the same smooth coefficient family and initial density, the spatial jets and ellipticity/correlation conditions in the signature.

**Conclusion.** The classical densities coincide throughout the closed periodic cylinder.

**Formal proof.** Project the forward equations to the common smooth scalar marginal, derive the conditional relative entropy identity, control the moment error with conditional Pinsker and apply Gronwall.

**Scope.** The theorem compares classical positive solutions. It does not include arbitrary rough density solutions.

Lean declaration `DufetelleMath.MathematicalFinance.classical_relative_entropy_uniqueness`
after `import LSV.Periodic.Entropy.ClassicalUniqueness`. [Lean source](../LSV/Periodic/Entropy/ClassicalUniqueness.lean)

[Related Lean applications](../AI/Domains/PDE.md)

### Source bound on the real physical-data radius

`dfm.pde.periodic-lsv-physical-data-radius-source-bound` · Level A · Certified

**Hypotheses.** Use the renormalized real time algebra, the reference inverse fields and the finite-radius inequalities of Section 5.

**Conclusion.** The physical-data parametrization of the four-term source satisfies the reference bound M_N throughout the real radius.

**Formal proof.** Use contraction of the fibre projection for the price marginal and expand the perturbation of the projected product for the factor moment. The resulting four half-ball bounds feed the normalized source estimate.

**Scope.** The complex time algebra and the derivative estimates require further results.

Lean declaration `DufetelleMath.MathematicalFinance.norm_periodicPhysicalNonlinearSource_le_reference`
after `import DufetelleMath.MathematicalFinance.PeriodicPhysicalNonlinearSource`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicPhysicalNonlinearSource.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### State derivative of the periodic residual on the strong graph

`dfm.pde.periodic-lsv-parabolic-residual-state-derivative` · Level A · Certified

**Hypotheses.** Use the unit-periodic renormalized zero-trace graph, invertible reference marginal and moment, and agreement of the six coefficient representatives with the smooth physical jets.

**Conclusion.** The Fréchet derivative in the state of the time rate minus the periodic nonlinear source equals the physical strong parabolic tangent.

**Formal proof.** Represent the two corrected fluxes and four spatial maps in the strong Bochner coordinate. Identify their sign using the spatial divergence, transport the time derivative by the graph map and apply the Fréchet chain rule.

**Scope.** The theorem assumes agreement of the six reference fields. A separate theorem supplies this agreement from their scalar evaluations.

Lean declaration `DufetelleMath.MathematicalFinance.fderiv_periodicParabolicResidual_state_eq_physical`
after `import DufetelleMath.MathematicalFinance.PeriodicTangentBochner`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicTangentBochner.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Supremum-norm time derivative of the physical inverse-density weight

`dfm.pde.periodic-lsv-appendix-inverse-weight-time-derivative` · Level A · Certified

**Hypotheses.** Use a continuous physical primitive path on the unit torus with conditional density bounded below by the positive constant pi0. Supply the jointly continuous pointwise time derivative on the spatial cell and a uniform bound D on it.

**Conclusion.** The clamped inverse-density weight has a continuous supremum-norm time derivative on the interior with norm at most D divided by pi0 squared.

**Formal proof.** Differentiate the reciprocal pointwise and use the Bochner primitive on the compact cell to identify the derivative in the supremum norm. Clamping preserves the norm of the resulting multiplier.

**Scope.** The result provides the weight derivative used in the time energy identity. It assumes continuity of the pointwise time derivative on the cell.

Lean declaration `DufetelleMath.MathematicalFinance.exists_tangentAppendixClosedWeight_timeDerivative_of_conditionalDensity`
after `import DufetelleMath.MathematicalFinance.TangentAppendixClosedWeightTime`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixClosedWeightTime.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Transport of the periodic parabolic inverse bound to the Section 5 norm

`dfm.pde.periodic-lsv-renormalized-inverse-bound` · Level A · Certified

**Hypotheses.** Give an invertible operator on the higher periodic graph and an inverse estimate in the renormalized Appendix A norm.

**Conclusion.** The operator on the complete renormalized graph is invertible with the given inverse bound in operator norm.

**Formal proof.** Represent the state and time derivative as a closed subspace of the sum-norm product. Identify its trajectories with the original graph and use uniqueness of the zero-trace continuous representative at every horizon.

**Scope.** The estimate is on the unit torus.

Lean declaration `DufetelleMath.MathematicalFinance.periodicRenormalizedInverse_bound`
after `import DufetelleMath.MathematicalFinance.PeriodicRenormalizedHigherEnergyGraph`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicRenormalizedHigherEnergyGraph.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weighted energy primitive on the full closed higher parabolic graph interval

`dfm.pde.periodic-lsv-appendix-closed-graph-energy-primitive` · Level A · Certified

**Hypotheses.** Use a trajectory in the zero-trace higher periodic parabolic graph, a continuous physical primitive path, and a continuous bounded supremum-norm time derivative of the inverse-density weight on the interior.

**Conclusion.** The energy of the continuous intermediate Sobolev trace is zero initially and equals the primitive of the integrable tested rate at every time of the closed physical interval.

**Formal proof.** Use whole-line Bochner representatives preserving the primitive and trace. The tested weak derivative is integrable by the bounded source form and Hölder. The interior identity extends to the endpoints by continuity.

**Scope.** The identity precedes the comparison of the tested rate with the differential budget for the physical parabolic source and the reconstruction of the scalar marginal.

Lean declaration `DufetelleMath.MathematicalFinance.tangentAppendixClosedEnergy_eq_integral_on_graph`
after `import DufetelleMath.MathematicalFinance.TangentAppendixClosedGraphPath`. [Lean source](../DufetelleMath/MathematicalFinance/TangentAppendixClosedGraphPath.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Coercivity of calibrated flux on marginal-preserving directions

`dfm.pde.marginal-flux-coercivity` · Level B · Certified

**Hypotheses.** On a factor fibre (0,L] with unnormalised Lebesgue measure, v lies in [1−δ,1+δ] almost everywhere, 0≤δ<1, π is a probability density in L² with norm at most P, and z∈L² has zero integral.

**Conclusion.** The derivative of the normalised flux obeys ⟨z,Tπz⟩≥c‖z‖², where c=(1−δ)/(1+δ)−((1+δ)δP√L)/(1−δ)².

**Formal proof.** Split the tangent operator into multiplication and a rank-one correction. Use the zero integral to replace v by v−1 in the correction and apply Cauchy–Schwarz.

**Scope.** The displayed constant can be nonpositive. Diffusive energy estimates require its strict positivity as a separate inequality.

Lean declaration `DufetelleMath.PartialDifferentialEquations.marginal_preserving_flux_coercivity`
after `import DufetelleMath.PartialDifferentialEquations.MarginalFluxCoercivity`. [Lean source](../DufetelleMath/PartialDifferentialEquations/MarginalFluxCoercivity.lean)

[Related Lean applications](../AI/Domains/PDE.md)

### Uniqueness for scalar probability-valued forward curves

`dfm.pde.scalar-forward-uniqueness` · Level B · Certified

**Hypotheses.** Use probability-valued curves with common initial law and the scalar forward solution certificates for the same uniformly elliptic coefficients under the signature’s regularity assumptions.

**Conclusion.** The two curves agree on the time interval in the theorem.

**Formal proof.** Apply the scalar distributional uniqueness argument to the weak equations, retaining the initial term and weak continuity of the measure curves.

**Scope.** Scalar uniqueness of the marginal supplies no uniqueness of a calibrated joint law.

Lean declaration `DufetelleMath.PartialDifferentialEquations.scalar_fokker_planck_probability_curve_unique`
after `import LSV.ScalarFokkerPlanckUniqueness`. [Lean source](../LSV/ScalarFokkerPlanckUniqueness.lean)

This result was already indexed in release 1.0.0.

[Related Lean applications](../AI/Domains/PDE.md)


## Numerical analysis

### Bochner primitive interpolation error on one time cell

`dfm.numerics.bochner-cell-interpolation` · Level A · Certified

**Hypotheses.** The cell has positive finite atomless time mass and the rate is a Bochner L² curve in a real Hilbert space.

**Conclusion.** The L² distance between the primitive and the primitive of the cell average is bounded by the cell mass times the L² norm of the rate.

**Formal proof.** Subtracting the average is an orthogonal projection onto zero-mean curves. Apply the Bochner primitive bound to the centered rate.

**Scope.** On an interval the constant-rate primitive is the affine interpolant. The theorem estimates each cell individually.

Lean declaration `DufetelleMath.Analysis.norm_timePrimitiveLp_sub_primitive_cell_average_le`
after `import Foundations.Analysis.TimeCellCentering`. [Lean source](../Foundations/Analysis/TimeCellCentering.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Conforming periodic Sobolev least squares with the jet inner product

`dfm.numerics.periodic-sobolev-least-squares` · Level A · Certified

**Hypotheses.** Take an invertible parabolic state operator into the periodic Bochner source space, a bound B on its inverse, and a finite-dimensional conforming trial space.

**Conclusion.** The residual in the Hilbert sum of derivative norms has a unique minimizing state. The existing inverse bound B controls the state error through this Hilbert residual.

**Formal proof.** Transfer the derivative tuple to the Hilbert sum of its coordinate spaces. The inverse transfer is contractive, so projection in the Hilbert source gives the original inverse bound.

**Scope.** This result gives exact continuous minimization on each conforming space. The Fourier cutoff and time interpolation error require separate estimates.

Lean declaration `DufetelleMath.MathematicalFinance.existsUnique_periodic_conforming_leastSquares`
after `import DufetelleMath.MathematicalFinance.PeriodicHilbertSource`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicHilbertSource.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Continuous sensitivity certificate from an approximate source and operator

`dfm.numerics.continuous-sensitivity-approximate-residual` · Level A · Certified

**Hypotheses.** The true state operator is invertible with a known inverse bound. The source error and the operator error are bounded in their continuous norms.

**Conclusion.** For any candidate the error is bounded by the inverse bound times the approximate continuous residual plus the source error and the operator error times the candidate norm.

**Formal proof.** Decompose the true residual, apply the triangle inequality and then the inverse bound.

**Scope.** Application to numeric data requires certified bounds in the continuous norms, including any discretization and quadrature errors.

Lean declaration `DufetelleMath.Analysis.norm_inverse_sub_le_approximate_residual`
after `import Foundations.Analysis.LinearLeastSquaresResidual`. [Lean source](../Foundations/Analysis/LinearLeastSquaresResidual.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Spectral tail bound outside the periodic rectangular cutoff

`dfm.numerics.periodic-fourier-tail` · Level A · Certified

**Hypotheses.** The nonnegative squared mode coefficients have a finite weighted sum at the strengthened order.

**Conclusion.** Outside the rectangular cutoff, the lower-order spectral norm is bounded by the strengthened-order norm times the cutoff weight to exponent −j/2.

**Formal proof.** At least one frequency exceeds the cutoff. Apply the lower bound to each spectral weight, sum the nonnegative terms, and take square roots.

**Scope.** The inequality is on the spectral budgets. Realizing the cutoff as an operator on the time graph is a separate construction.

Lean declaration `DufetelleMath.MathematicalFinance.periodicUnitFourierTail_sqrt_le`
after `import DufetelleMath.MathematicalFinance.PeriodicFourierTail`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicFourierTail.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unique conforming least-squares sensitivity and residual bound

`dfm.numerics.conforming-least-squares` · Level A · Certified

**Hypotheses.** The continuous linear state operator into a real inner-product space is invertible with inverse norm at most B. The conforming trial space is finite dimensional.

**Conclusion.** There is a unique conforming minimizer. B times its continuous residual bounds the state error and is at most B times the operator norm times any conforming approximation error.

**Formal proof.** Orthogonally project the source onto the finite-dimensional operator image and use injectivity and the inverse bound.

**Scope.** Convergence requires approximation in the state norm. The Fourier and time approximation rates require separate estimates.

Lean declaration `DufetelleMath.Analysis.existsUnique_conforming_leastSquares`
after `import Foundations.Analysis.LinearLeastSquaresResidual`. [Lean source](../Foundations/Analysis/LinearLeastSquaresResidual.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Strong stability of smoothed scalar diffusion approximations

`dfm.numerics.scalar-euler-stability` · Level B · Certified

**Hypotheses.** The bounded positive local variance has bounded first and second weak price derivatives and continuous spatial sections. Couple solutions of the original and the smoothed scalar equations under a common martingale Brownian driver with the stated square compensator. Initial differences are in L² and converge to zero in L².

**Conclusion.** The scalar approximations converge strongly in the theorem’s L² path norm.

**Formal proof.** Separate coefficient approximation errors from path differences on the common Brownian base, use the martingale estimates, and close the stability inequality.

**Scope.** This is a common-driver stability result for smooth coefficient approximations. It does not assert an Euler time-discretization rate.

Lean declaration `LSV.OriginalLSVCoefficientValues.scalarApproximation_strong_L2_convergence`
after `import LSV.ScalarApproximationStability`. [Lean source](../LSV/ScalarApproximationStability.lean)

This result was already indexed in release 1.0.0.


## Mathematical finance

### A fibre law with all power moments and no essential bound on the conditional cost

`dfm.finance.fibre-moments-essential-obstruction` · Level A · Certified

**Hypotheses.** On fibre n put equal masses on exp(n) and exp(−n). Use outer masses proportional to exp(−n²) for n ≥ 1.

**Conclusion.** The product of the direct and inverse fibre moments exceeds every proposed essential bound. Every real power moment is integrable under the same law.

**Formal proof.** Normalize the positive countable masses. Gaussian decay controls each weighted exponential moment. The fibre product is cosh²(n), and every fibre has positive mass.

**Scope.** The countable law isolates what moment bounds imply. The printed dyadic masses instead give a divergent first moment.

Lean declaration `DufetelleMath.MathematicalFinance.gaussianTwoPointFibreMeasure_not_ae_bounded_moment_product`
after `import DufetelleMath.MathematicalFinance.FibreMomentObstruction`. [Lean source](../DufetelleMath/MathematicalFinance/FibreMomentObstruction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### A posteriori price certificate for a marked calibrated tree

`dfm.finance.calibrated-tree-posterior-price` · Level A · Certified

**Hypotheses.** At each step the marked row errors satisfy the recurrence from the stochastic trial kernel, positive fibre masses, and the measured residual. The terminal award bounds sum to at most one.

**Conclusion.** The terminal price error is at most the bound obtained by propagating the residuals with the exact finite recurrence.

**Formal proof.** The trial kernel contracts signed row errors. Fibrewise cancellation bounds the effect of changing the variance multiplier. Propagation by induction and the terminal payoff bounds give the price estimate.

**Scope.** The certificate uses the measured residuals of an admissible trajectory. A floating-point implementation needs certified bounds for those residuals.

Lean declaration `DufetelleMath.MathematicalFinance.abs_calibratedTree_price_le_defect_budget`
after `import DufetelleMath.MathematicalFinance.CalibratedTreeDefect`. [Lean source](../DufetelleMath/MathematicalFinance/CalibratedTreeDefect.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Adapted Lamperti realization of the variance clock

`dfm.finance.variance-clock-transformed-spot` · Level A · Certified

**Hypotheses.** The nonnegative factor has measurable adapted continuous paths and a uniform mean bound. The common continuous martingale driver has unit bracket. The transformed drift profile is bounded and Lipschitz with a continuous nonnegative derivative.

**Conclusion.** Each deterministic continuous height admits a measurable continuous adapted transformed spot with its finite-energy Itô noise.

**Formal proof.** Construct the progressively measurable square-root-factor integral, solve the dissipative Volterra equation continuously in its two paths, and stop the inputs to prove adaptedness.

**Scope.** The theorem assumes the autonomous factor and driver. Identifying the inverse image with the log-spot stochastic differential equation requires an inverse Itô formula.

Lean declaration `DufetelleMath.MathematicalFinance.exists_varianceClock_transformed_spot`
after `import DufetelleMath.MathematicalFinance.VarianceClockTransformedFlow`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockTransformedFlow.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Additive flow in a time-dependent Lamperti coordinate

`dfm.finance.time-dependent-lamperti-flow` · Level A · Certified

**Hypotheses.** Leverage is positive and bounded. The profile derivatives and factor are continuous and the spatial drift satisfies the stated uniform derivative bounds.

**Conclusion.** The global inverse coordinate is jointly continuous and each continuous additive input has a unique transformed path on the finite time band.

**Formal proof.** Use the inverse Lipschitz estimate, integrate the velocity bound and apply the weighted causal contraction.

**Scope.** The result takes the factor and additive path as inputs. The stochastic identification requires separately applying Itô and constructing the driving integral.

Lean declaration `DufetelleMath.MathematicalFinance.existsUnique_timeLampertiFlow`
after `import DufetelleMath.MathematicalFinance.TimeDependentLamperti`. [Lean source](../DufetelleMath/MathematicalFinance/TimeDependentLamperti.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Affine Riccati propagation with a terminal variance load

`dfm.finance.affine-riccati-cell` · Level A · Certified

**Hypotheses.** The nonzero discriminant satisfies the quadratic relation and the normalized denominator belongs to the slit plane.

**Conclusion.** The cell load and logarithmic immigration term have the exact time derivatives of the affine Riccati system.

**Formal proof.** Differentiate the homogeneous numerator and denominator, then use the quotient and logarithm differentiation rules.

**Scope.** The complex logarithm uses the stated branch. The identification with a stochastic characteristic function requires the law and moment hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.hasDerivAt_affineCell_time`
after `import DufetelleMath.MathematicalFinance.AffineRiccatiCell`. [Lean source](../DufetelleMath/MathematicalFinance/AffineRiccatiCell.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic periodic recalibration with perturbations on the short cylinder

`dfm.pde.periodic-lsv-intrinsic-short-time-branch` · Level A · Certified

**Hypotheses.** Take a positive horizon and smooth unit-periodic physical fields with strictly positive density and variances and a uniform strict correlation bound.

**Conclusion.** There is a common positive initial interval and an analytic branch in the native short coefficient space. Its zero-trace increment solves the exact short physical source equation and has zero total mass at every time.

**Formal proof.** Freeze the initial density and use the inverse on the auxiliary cylinder. A continuous extension transfers the short perturbation to the auxiliary analytic cutoff solution. Restriction preserves its state, rate, and physical source. Conservation transfers through the continuous trace.

**Scope.** The solution is constructed in the periodic higher Sobolev graph. Identifying it with a stochastic path law uses a separate result.

Lean declaration `DufetelleMath.MathematicalFinance.exists_analytic_periodicShortTimeRecalibration_fromInitial`
after `import DufetelleMath.MathematicalFinance.PeriodicShortTimeBranch`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicShortTimeBranch.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic recalibration branch from the physical endpoint inverse

`dfm.pde.periodic-lsv-branch-from-physical-endpoint` · Level A · Certified

**Hypotheses.** Use the unit-periodic smooth primitive jets, a strict correlation bound and the lower bound and time derivative control of the conditional density required by the endpoint inverse theorem.

**Conclusion.** The physical reference fields admit an analytic centered branch with a positive quantitative radius below the common half-margin. The four reciprocal constraints and the reference square-root representation are retained.

**Formal proof.** Identify the Fréchet state derivative with the physical endpoint tangent, transfer its bounded inverse into the renormalized state norm, and apply the periodic analytic branch at the radius chosen by the admissibility estimate.

**Scope.** The branch solves the centered equation. Identifying it with the original unforced equation uses the evolution equation of the reference.

Lean declaration `DufetelleMath.MathematicalFinance.exists_analytic_periodicPhysicalReferenceBranch`
after `import DufetelleMath.MathematicalFinance.PeriodicPhysicalReferenceBranch`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicPhysicalReferenceBranch.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Backward L² adjoint for the variance-clock Jacobian

`dfm.finance.variance-clock-backward-l2-adjoint` · Level A · Certified

**Hypotheses.** The linear occupation response satisfies a prefix energy estimate. The continuous diagonal multiplier is nonvanishing.

**Conclusion.** The L² adjoint consists of the diagonal multiplier and a suffix integral. Its backward equation has a unique L² solution for every L² source.

**Formal proof.** Use the causal L² inverse, the jointly measurable kernel, the transposed square-integrable pairing, and invertibility of the adjoint.

**Scope.** The backward equation holds almost everywhere in calendar time.

Lean declaration `DufetelleMath.MathematicalFinance.exists_varianceClock_backward_L2_adjoint`
after `import DufetelleMath.MathematicalFinance.VarianceClockBackwardAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockBackwardAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Borel fixing price remainder from terminal jet envelopes

`dfm.finance.gaussian-grid-terminal-jet-price` · Level A · Certified

**Hypotheses.** A jointly measurable and smooth conditional terminal transport has a positive Gaussian Jacobian. Each cell has uniform terminal jet envelopes and a nonnegative directional size with an L⁴ budget.

**Conclusion.** The expected payoff has a first variation given by the integrated initial Gaussian score. The remainder on the physical segment is bounded by the payoff bound times a constant times the squared calendar size.

**Formal proof.** Identify the Gaussian relative density derivatives at the true fixing. Marginal reserve laws follow from the joint product law. Sum the directional cell sizes and use the integrated density Taylor bound.

**Scope.** The directional sizes and their uniform L⁴ budgets are inputs. The calibrated adjoint also uses linearity of the sampled first scores across directions.

Lean declaration `DufetelleMath.MathematicalFinance.abs_smooth_gaussian_fixing_price_taylor_of_cell_terminal_jet_envelopes`
after `import DufetelleMath.MathematicalFinance.GaussianFixingTerminalJetPrice`. [Lean source](../DufetelleMath/MathematicalFinance/GaussianFixingTerminalJetPrice.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Bounded Borel price Taylor estimate from physical Gaussian fixing scores

`dfm.finance.smooth-gaussian-fixing-price-taylor` · Level A · Certified

**Hypotheses.** Independent Gaussian reserves drive jointly measurable transition maps with positive Gaussian Jacobian and three derivatives in the shock and reserve. The first relative score is integrable at the reference and the second scores have a uniform L¹ bound under the physical fixing laws.

**Conclusion.** The Borel price has the relative-score first term and a remainder bounded by half the second-score L¹ budget times the payoff bound.

**Formal proof.** An implicit inverse gives two continuous derivatives of each Gaussian density. Combine the transitions into the fixing density, identify its derivatives measurably, and apply the scalar integrated Taylor estimate after changing measure.

**Scope.** Uniform score budgets and the identification of the driving family are inputs.

Lean declaration `DufetelleMath.MathematicalFinance.abs_smooth_gaussian_fixing_price_taylor`
after `import DufetelleMath.MathematicalFinance.SmoothGaussianFixingPrice`. [Lean source](../DufetelleMath/MathematicalFinance/SmoothGaussianFixingPrice.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Bounded L² inverse of normalized variance-clock feedback

`dfm.finance.variance-clock-normalized-l2-inverse` · Level A · Certified

**Hypotheses.** The linear feedback satisfies a prefix L² energy bound on continuous curves on a finite horizon.

**Conclusion.** The identity plus the extended feedback is continuously invertible on L². On continuous shocks its inverse agrees with the continuous-curve inverse.

**Formal proof.** Apply the exponential weight to invert the feedback on continuous curves and lift that inverse to L² using the continuous range of the causal part.

**Scope.** The operator is normalized to have identity as its diagonal term.

Lean declaration `DufetelleMath.MathematicalFinance.exists_varianceClock_causalL2_feedback_inverse`
after `import DufetelleMath.MathematicalFinance.VarianceClockCausalL2Inverse`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockCausalL2Inverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Calendar primitive of a flux asymptotic at the flat profile scale

`dfm.finance.flat-calendar-flux-price-separation` · Level A · Certified

**Hypotheses.** The flux is locally interval integrable to the right of the activation date and its ratio to the flat exponential profile tends to a finite coefficient.

**Conclusion.** The integral has the same coefficient at the scale h cubed times the flat profile over two. A positive coefficient forces a strictly positive primitive for all sufficiently small positive times.

**Formal proof.** Sandwich the flux integral between constant multiples of the flat-profile integral. Apply the explicit asymptotic for that integral.

**Scope.** The theorem takes the flux ratio as input. Proving that ratio for the physical diffusion requires the stochastic coupling and the weighted flux identity.

Lean declaration `DufetelleMath.MathematicalFinance.tendsto_flatCalendarFlux_integral_ratio`
after `import DufetelleMath.MathematicalFinance.FlatCalendarAsymptotic`. [Lean source](../DufetelleMath/MathematicalFinance/FlatCalendarAsymptotic.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Calibrated existence for a price rescaling of the interval model

`dfm.calibration.relative-variance-existence` · Level A · Certified

**Hypotheses.** V5 data satisfy the weighted bounds, the initial moment conditions and sectionwise scale integrability for scalar realizations. AdditionalBounds and SecondDerivative supply the remaining hypotheses of the interval construction.

**Conclusion.** One selected weak solution restores the physical conditional moment and diffusion quotient, with local Sobolev regularity of the normalized log moment. Under autonomy and factor pathwise uniqueness the same law admits a strong realization.

**Formal proof.** Compare relative powers on the normalizing segment. Apply interval existence to the normalized field, retain its occupation moment and use conditional expectation with Hölder on time slices.

**Scope.** The existence proof still requires a uniform correlation gap, quadratic confinement, envelopes at all positive rates and the extra scalar derivative. It gives no uniqueness between nonlinear laws.

Lean declaration `LSV.Calibration.V5.relative_existence`
after `import LSV.Calibration.V5.Existence`. [Lean source](../LSV/Calibration/V5/Existence.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Calibrated strong realization for the positive-factor profile

`dfm.calibration.positive-strong-realization` · Level A · Certified

**Hypotheses.** Use the positive-factor weak data and its original joint initial moment class, with ν>max(1,γ+ω). In addition, the strong input requires a uniform time bound on the price-Lipschitz constant of correlation on each compact subset of ℝ×(0,∞).

**Conclusion.** The physical path law of the same selected weak solution is strongly realized, with its own moment and positive-domain pathwise uniqueness in the stated class.

**Formal proof.** Use direct/inverse moments to exhaust compact positive intervals and supply the reciprocal moment estimates for that same solution, then apply local factor comparison and the log-price realization theorem.

**Scope.** The conclusion preserves the selected law and the interval (0,∞). It leaves the global nonlinear problem open.

Lean declaration `LSV.PositiveFactor.positive_factor_calibrated_strong_log_realization`
after `import LSV.StrongExistence.PositiveProfileStrongExistence`. [Lean source](../LSV/StrongExistence/PositiveProfileStrongExistence.lean)

[Related Lean applications](../AI/Domains/MathematicalFinance.md)

### Calibrated strong realization for the real-factor profile

`dfm.calibration.real-strong-realization` · Level A · Certified

**Hypotheses.** Use the real coefficient and initial-law contract of calibrated weak existence, the derivative and regularity hypotheses in the actual signature, and almost-everywhere-in-time local Lipschitz regularity of log variance in the factor variable.

**Conclusion.** One chosen weak solution retains its path law, calibration moment, price-density properties and a strong log-price realization with the recorded uniqueness class.

**Formal proof.** Discharge the sectional regularity from the same weak solution’s moment and density bounds. Prove the local scalar factor comparison, then apply the specified-law strong realization theorem.

**Scope.** Use the exact factor and correlation hypotheses of the real profile. A general multidimensional Sobolev-drift theorem is unnecessary to apply this result.

Lean declaration `LSV.OriginalLSVCoefficientValues.real_factor_calibrated_strong_log_realization`
after `import LSV.StrongExistence.RealProfileStrongExistence`. [Lean source](../LSV/StrongExistence/RealProfileStrongExistence.lean)

[Related Lean applications](../Examples/ConstantCoefficients.lean)

### Calibrated weak existence on an open factor interval

`dfm.calibration.open-interval-weak-existence` · Level A · Certified

**Hypotheses.** On a positive finite horizon assume the scalar variance and its weak price derivatives satisfy Target. The Borel full-state data satisfy Model, Potential, Directions and Bounds, with one time-dependent confinement function and a common power range. The joint initial law is supported on the strip and integrates the price and the initial potential.

**Conclusion.** One law of continuous paths stays in the strip and solves the correlated equations with the exact current-price conditional moment at almost every time. It matches the scalar marginal at every time, has a strictly positive continuous log-price density at positive times and a true price martingale. One zero-extended occupation density satisfies both Sobolev estimates for every allowed exponent.

**Formal proof.** Both constructions fix the scalar marginal and control entropy and confinement. The original proof extends an interior equation to the plane. The second proof, LSV.Interval.Direct.calibrated_weak_existence in LSV.Direct, solves the corrected moments from zero and uses planar tests at finite rank. Both superpose after a time change, prove non-exit and recover the Brownian drivers.

**Scope.** The result selects a weak law. It provides neither nonlinear uniqueness nor the endpoint Sobolev exponent. Separate proofs specialize the construction to real, positive and time-dependent Heston factors.

Lean declaration `LSV.Interval.calibrated_weak_existence`
after `import LSV.Interval.GeneralTheorem`. [Lean source](../LSV/Interval/GeneralTheorem.lean)

[Related Lean applications](../verification/IntervalAxioms.lean)

### Calibrated weak existence with a positive factor

`dfm.calibration.positive-weak-existence` · Level A · Certified

**Hypotheses.** The factor drift is bounded below by A−By and has linear absolute growth. The diffusion is s(t,y)√y, with positive polynomial lower bound, upper bound s₊, and the stated local Lipschitz and derivative controls. Variance is positive with the lower and upper polynomial/inverse-power envelopes in y after removing a deterministic time factor. Log variance and correlation have the specified local factor regularity. Correlation is bounded away from ±1. The initial factor is positive, has all positive moments and all inverse moments of order below ν. The general positive initial price contract has all polynomial log-price and positive price-exponential moments.

**Conclusion.** There exists a calibrated weak solution with the stated positive-factor Sobolev regularity and its original joint initial law.

**Formal proof.** Regularize and approximate on compact factor ranges, propagate positive/inverse moments, and identify the limiting conditional quotient and fluxes before reconstructing the local stochastic equations.

**Scope.** The threshold is ν=2A/s₊²>max(1,γ+ω), where γ and ω govern the variance envelopes near zero. The Heston adapter has its own weaker price moment contract.

Lean declaration `LSV.PositiveFactor.positive_factor_calibrated_weak_existence`
after `import LSV.MainTheorems.PositiveFactorCalibratedWeakExistence`. [Lean source](../LSV/MainTheorems/PositiveFactorCalibratedWeakExistence.lean)

[Related Lean applications](../AI/Domains/MathematicalFinance.md)

### Calibrated weak existence with a real factor

`dfm.calibration.real-weak-existence` · Level A · Certified

**Hypotheses.** On a positive finite horizon the measurable real-factor coefficients have bounded positive price/factor diffusion, sub-Gaussian factor drift and inverse factor diffusivity, a one-sided drift bound, subquadratic log variance, and correlation bounded away from ±1. The input also includes the classical source derivative bounds, bounded weak first and second price derivatives of local variance and spatial continuity. The joint initial law has E[eˣ] and E[e²λʸ²] finite, λ>0.

**Conclusion.** A single canonical calibrated weak solution carries the stated generator fluxes and a jointly Borel strictly positive log-price density for all positive times.

**Formal proof.** Approximate on periodic domains, extract a common limit with weighted flux identities, reconstruct the martingale/Brownian equations, and identify the price-density version for the same law.

**Scope.** No independence of the initial coordinates is imposed. The conclusion supplies a selected law without general nonlinear uniqueness.

Lean declaration `LSV.OriginalLSVCoefficientValues.calibrated_weak_existence`
after `import LSV.MainTheorems.CalibratedWeakExistence`. [Lean source](../LSV/MainTheorems/CalibratedWeakExistence.lean)

[Related Lean applications](../Examples/ConstantCoefficients.lean)

### Causal transfer of the renormalized periodic inverse bound

`dfm.pde.periodic-lsv-initial-interval-inverse-bound` · Level A · Certified

**Hypotheses.** Take invertible operators on a full and a shorter initial interval whose spatial families agree on the short interval. Assume the full inverse bound in the renormalized norm.

**Conclusion.** The same bound applies to the short inverse in the renormalized norm that includes the continuous trace.

**Formal proof.** Extend the short source by zero and restrict the full solution. Bochner coordinate restrictions preserve the primitive relation and intertwine the operators. The continuous traces agree on the shorter interval and their norm does not increase.

**Scope.** The comparison uses identical spatial coefficients inside the shorter interval.

Lean declaration `DufetelleMath.MathematicalFinance.periodicHigherInitialInverse_renormalized_bound`
after `import DufetelleMath.MathematicalFinance.PeriodicInitialGraphRestriction`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicInitialGraphRestriction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Closed half-plane and energy bound for the Heston characteristic Riccati equation

`dfm.finance.heston-characteristic-riccati-energy` · Level A · Certified

**Hypotheses.** A continuous complex solution satisfies the Heston characteristic Riccati equation on a compact real time interval, with nonnegative mean reversion, correlation in the allowed band, and initial exponent in the closed left half-plane.

**Conclusion.** The real part remains nonpositive and the squared norm has an explicit exponential bound in terms of the initial exponent and the constant term of the Riccati field.

**Formal proof.** Complete the square in the real component and use integrating factors in the real and squared-norm equations.

**Scope.** The estimate holds on the supplied solution interval. The pricing representation uses additional stochastic arguments.

Lean declaration `DufetelleMath.MathematicalFinance.hestonCharacteristicRiccati_normSq_le`
after `import DufetelleMath.MathematicalFinance.HestonAffineCharacteristic`. [Lean source](../DufetelleMath/MathematicalFinance/HestonAffineCharacteristic.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Common cellwise Gaussian reserves for actual variance-clock noise families

`dfm.finance.common-variance-clock-cell-reserves` · Level A · Certified

**Hypotheses.** A countable height family and independent driver on a factor product have finite-energy Itô certificates for the full noises and their restrictions to disjoint deterministic cells. The factor provides a positive continuous clock.

**Conclusion.** The normalized cellwise reserves form an independent standard Gaussian vector independent of the factor and the whole family of continuous residual paths. The reserve loading for each increment is its weighted clock prefix.

**Formal proof.** Identify supported Itô integrals with full increments, then assemble the orthogonal reserve decompositions of the frozen Gaussian laws simultaneously for the countable family.

**Scope.** Full and cell-supported Itô certificates are hypotheses. The associated linear-combination theorem uses a finite basis of noises.

Lean declaration `DufetelleMath.MathematicalFinance.exists_actual_varianceClock_cell_noise_family_decomposition`
after `import DufetelleMath.MathematicalFinance.FactorVarianceClockCellReserves`. [Lean source](../DufetelleMath/MathematicalFinance/FactorVarianceClockCellReserves.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Common moment envelopes for the physical height score jets

`dfm.finance.physical-height-jet-envelope-transfer` · Level A · Certified

**Hypotheses.** The physical terminal jets come from affine reference Lamperti paths. Clock, reciprocal clock, and factor occupations have the indicated moments, with a common deterministic bound on the base height.

**Conclusion.** One random coefficient for each jet controls the entire family, with linear or quadratic dependence on the common directional size.

**Formal proof.** The dissipative bounds on the affine paths hold at their terminal values. The resulting occupation polynomials have all finite moments independently of the direction.

**Scope.** The reference cells and their occupation and noise budgets are inputs. The calibrated Borel adjoint also uses linearity of the integrated first score.

Lean declaration `DufetelleMath.MathematicalFinance.varianceClock_affine_reference_uniform_height_jet_envelopes`
after `import DufetelleMath.MathematicalFinance.VarianceClockPhysicalScoreEnvelopes`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockPhysicalScoreEnvelopes.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Conditional factorial occupation budget on a closed terminal-smile interval

`dfm.finance.terminal-smile-closed-interval-occupation` · Level A · Certified

**Hypotheses.** The spot and occupation rates have continuous paths. A bounded log-spot potential gives a compensated martingale for each continuous nonnegative compactly supported spatial weight. The active rate is bounded by a constant times the quadratic variation rate.

**Conclusion.** All conditional moments of occupation of a closed interval are bounded by the corresponding factorial times powers of twice the interval length times the rate comparison constant.

**Formal proof.** Use the bounded potential for the first moment on each past event, iterate by the ordered time identity, and approximate the interval from above by continuous weights with nearly the same mass.

**Scope.** The potential compensation is a hypothesis of the theorem. Constructing that martingale for the physical active-window law is a separate stochastic obligation.

Lean declaration `DufetelleMath.MathematicalFinance.terminalSmile_compactOccupation_factorial_bound`
after `import DufetelleMath.MathematicalFinance.TerminalSmileCompactOccupation`. [Lean source](../DufetelleMath/MathematicalFinance/TerminalSmileCompactOccupation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Conditional fixing density identified by the Lamperti cell equations

`dfm.finance.lamperti-fixing-path-conditional-density` · Level A · Certified

**Hypotheses.** Measurable cell data satisfy the dissipative variance-clock bounds. The reserve vector is independent of the background, and the actual cell paths solve the frozen integral equations.

**Conclusion.** The actual fixing law with its background has the product of the measurable Lamperti terminal transition densities.

**Formal proof.** Use dissipative uniqueness to identify each cell path with its terminal transport, then identify the full fixing recursion and apply the conditional product-density theorem.

**Scope.** The integral equations of the individual physical cells are supplied as hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.exists_lamperti_fixings_conditional_density`
after `import DufetelleMath.MathematicalFinance.LampertiFixingsConditionalDensity`. [Lean source](../DufetelleMath/MathematicalFinance/LampertiFixingsConditionalDensity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Constant-factor ATM reference trace and its exact leading variation

`dfm.finance.atm-flat-trace-relative-variation` · Level A · Certified

**Hypotheses.** The constant variance factor and the maturity-averaged leverage are positive. The parameter shock is a relative variation of the averaged leverage.

**Conclusion.** The normalized trace is the Gaussian reference expression. The relative derivative is the shock times the trace times −(1/2+v t b̄/8). The ATM implied-volatility speed and its variation have exact derivative formulas.

**Formal proof.** Evaluate the Gaussian density at the forward log-strike and differentiate its square-root prefactor and exponential. Differentiate the Black–Scholes formula for the normalized implied-volatility speed.

**Scope.** Replacing the actual random factor by its constant starting value with a controlled derivative error is a separate step.

Lean declaration `DufetelleMath.MathematicalFinance.atmFlatTrace_hasDerivAt_relative`
after `import DufetelleMath.MathematicalFinance.AtmFlatTrace`. [Lean source](../DufetelleMath/MathematicalFinance/AtmFlatTrace.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Constructive lower bound for the variance-weighted smile density

`dfm.finance.smile-weighted-gaussian-density-minorant` · Level A · Certified

**Hypotheses.** The factor has a positive mean lower bound and a finite second moment. Integrated variance, inverse integrated variance and squared correlated displacement have finite first-moment budgets. The conditional variance has prescribed lower and upper ratios to integrated variance.

**Conclusion.** The variance-weighted Gaussian mixture density has an explicit strictly positive lower bound on each specified bounded strike window.

**Formal proof.** Apply Markov to three tails, use the variance-weighted Cauchy inequality to retain at least half of the mean lower bound, and bound the Gaussian density pointwise on the good event. The same moment inputs give integrability of the weighted Gaussian density by Hölder.

**Scope.** The conditional variance and displacement budgets are inputs. The result is a bound for the stated mixture; applying it to a diffusion requires identification of its conditional law.

Lean declaration `DufetelleMath.MathematicalFinance.smile_weighted_density_lower_of_moment_budgets`
after `import DufetelleMath.MathematicalFinance.SmileGaussianMinorant`. [Lean source](../DufetelleMath/MathematicalFinance/SmileGaussianMinorant.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Continuous equivalence in the weighted terminal smile Fourier charts

`dfm.finance.terminal-smile-fourier-chart-equivalence` · Level A · Certified

**Hypotheses.** The reference volatility is nonzero and the window starts at positive time strictly before the fixing. The response uses the terminal constant-variance Fourier multiplier.

**Conclusion.** Multiplication by the frequency weight times the terminal multiplier is a continuous linear equivalence on the L² charts, with explicit bounds in both directions.

**Formal proof.** The multiplier has two-sided inverse-quadratic frequency bounds. Both the weighted multiplier and its reciprocal act by bounded multiplication in L² and are inverse almost everywhere.

**Scope.** The equivalence concerns the normalized terminal response on weighted Fourier charts. Identifying the multiplier with the first variation of the actual put premium uses a separate Duhamel formula.

Lean declaration `DufetelleMath.MathematicalFinance.exists_terminalSmileMultiplier_fourier_chart_equiv`
after `import DufetelleMath.MathematicalFinance.TerminalSmileFourierChart`. [Lean source](../DufetelleMath/MathematicalFinance/TerminalSmileFourierChart.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Continuous strong source at a smooth periodic reference

`dfm.pde.periodic-lsv-continuous-reference-source` · Level A · Certified

**Hypotheses.** Use smooth unit-periodic reference data with jointly continuous spatial jets to order s+2, and time-algebra coefficients realizing the smooth flux coefficients.

**Conclusion.** The spatial source at zero increment has a continuous time representative in H^s for the strong Bochner equation.

**Formal proof.** Realize each of the four physical flux products by its continuous H^(s+2) representative. Apply the four bounded spatial source maps and combine their values.

**Scope.** The result concerns the reference source used in the initial-interval cutoff.

Lean declaration `DufetelleMath.MathematicalFinance.exists_periodicPhysicalSource_continuous_reference`
after `import DufetelleMath.MathematicalFinance.PeriodicContinuousReferenceSource`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicContinuousReferenceSource.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Convexity bound for independent neighboring strike shocks

`dfm.finance.strike-densification-radius` · Level A · Certified

**Hypotheses.** Three strikes have equal positive spacing and the central premium increment is positive. All sufficiently small positive relative shocks at the middle strike are feasible as put prices of probability laws.

**Conclusion.** The radius is at most M times the squared strike spacing divided by twice the central premium increment, when the reference butterfly is bounded by the density ceiling M times the squared spacing.

**Formal proof.** Use nonnegativity of the normalized butterfly under each candidate law and the exact reduction in the reference butterfly.

**Scope.** The result concerns independent strike shocks with fixed outer strikes. It applies to arbitrary feasible final laws.

Lean declaration `DufetelleMath.MathematicalFinance.strikeDensification_radius_le_of_market_feasible`
after `import DufetelleMath.MathematicalFinance.StrikeDensificationObstruction`. [Lean source](../DufetelleMath/MathematicalFinance/StrikeDensificationObstruction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Damped transform of a displaced put

`dfm.finance.displaced-damped-transform` · Level A · Certified

**Hypotheses.** The complex argument has strictly negative real part, and the shifted payoff is supported below its log-strike.

**Conclusion.** The payoff integral equals its scale times the damped exponential at the strike divided by the product of the two explicit linear factors.

**Formal proof.** Split the payoff into two integrable complex exponentials and apply the improper integral formula.

**Scope.** Identification of the corresponding expectation requires the characteristic transform and an inversion theorem.

Lean declaration `DufetelleMath.MathematicalFinance.displacedPut_laplaceTransform`
after `import DufetelleMath.MathematicalFinance.DisplacedPayoffLaplace`. [Lean source](../DufetelleMath/MathematicalFinance/DisplacedPayoffLaplace.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Derivative of a factor-state insertion in the affine transform

`dfm.finance.affine-factor-insertion` · Level A · Certified

**Hypotheses.** The left transfer determinant is one, the transformed denominator stays nonzero at the expansion point, and the amplitude power is an integer.

**Conclusion.** The factor insertion derivative has the prescribed quotient term and the denominator-amplitude term.

**Formal proof.** Differentiate the scalar quotient and the integer power, then simplify using the determinant identity.

**Scope.** The statement concerns the transfer formula and its derivative before identifying it with the expectation.

Lean declaration `DufetelleMath.MathematicalFinance.hasDerivAt_affine_factor_insertion`
after `import DufetelleMath.MathematicalFinance.MarkedAffineTransform`. [Lean source](../DufetelleMath/MathematicalFinance/MarkedAffineTransform.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Direct data differential of the recalculated periodic LSV source

`dfm.pde.periodic-lsv-direct-data-source-derivative` · Level A · Certified

**Hypotheses.** Use the physical source on the time algebra at the reference. Vary local variance, factor variance, correlation, volatility and drift with the density held fixed.

**Conclusion.** The direct derivative is the sum of the four spatial source terms with their explicit coefficient variations, including the weighted factor variance correction.

**Formal proof.** Differentiate the normalized quotient factors along a line and apply the product rule to the square-root flux, without dividing by the correlation.

**Scope.** The result is the direct source variation at the reference, which is the right hand side for the state tangent.

Lean declaration `DufetelleMath.MathematicalFinance.fderiv_periodicPhysicalNonlinearSourceOnIncrements_data_apply`
after `import DufetelleMath.MathematicalFinance.PeriodicNonlinearSourceDerivative`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicNonlinearSourceDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Directional derivatives and factor energy of the local smile tilt

`dfm.finance.smile-local-tilt-variations` · Level A · Certified

**Hypotheses.** Restrict the affine spot deformation coefficients to one parameter line with positive spatial Jacobian at the given parameter.

**Conclusion.** The first and second ordinary derivatives of the orthogonal drift tilt are the explicit quotient variations. Companion theorems bound their generating terms and control the quadratic energy by the direct and inverse factor moments.

**Formal proof.** Differentiate both affine quotients explicitly, use the spatial Jacobian lower bound of one half, and separate the terms proportional to square-root variance and inverse square-root variance.

**Scope.** These are deterministic coefficient and energy statements. A stochastic change of measure is a separate construction.

Lean declaration `DufetelleMath.MathematicalFinance.smileLocalTilt_variations`
after `import DufetelleMath.MathematicalFinance.SmileLocalTilt`. [Lean source](../DufetelleMath/MathematicalFinance/SmileLocalTilt.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Directional moment envelopes for nonlinear Gaussian density scores

`dfm.finance.nonlinear-gaussian-score-directional-gain` · Level A · Certified

**Hypotheses.** The Gaussian coordinate and the Jacobian coefficients have all the stated finite moments. First terminal jets have the envelope of their direction and mixed jets have the product envelope.

**Conclusion.** The first scores have the respective directional envelopes and the mixed score has their product envelope. A square-integrable first-score envelope or two fourth-moment directional envelopes give the stated L¹ estimates.

**Formal proof.** Propagate the envelopes through the exact Gaussian score polynomials, then use Cauchy–Schwarz and Hölder under the physical law without assuming independence between the coefficients and the envelopes.

**Scope.** The stochastic envelope bounds for the terminal jets are hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.gaussian_mixed_score_directional_envelope`
after `import DufetelleMath.MathematicalFinance.GaussianTransportDirectionalScores`. [Lean source](../DufetelleMath/MathematicalFinance/GaussianTransportDirectionalScores.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Displacement derivative of an expected put

`dfm.finance.displaced-put-price-derivative` · Level A · Certified

**Hypotheses.** The underlying is integrable under a finite measure. The displacement is less than one and the transformed strike has zero atom.

**Conclusion.** The derivative of the displaced put is the expectation of the centered underlying on the strict exercise event.

**Formal proof.** Use the integrable pointwise Lipschitz bound when differentiating the positive part under the integral.

**Scope.** A log-density input is needed to interpret the second-price derivative as an explicit density value.

Lean declaration `DufetelleMath.MathematicalFinance.hasDerivAt_integral_displaced_put`
after `import DufetelleMath.MathematicalFinance.DisplacedPutDerivatives`. [Lean source](../DufetelleMath/MathematicalFinance/DisplacedPutDerivatives.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Early-correlated Itô construction for the two-fixing covariance test

`dfm.finance.two-fixing-early-correlated-ito` · Level A · Certified

**Hypotheses.** A continuous Gaussian unit-clock driver has the stated martingale properties. Price and factor volatilities are positive. The deterministic correlation vanishes beyond the cutoff and has strictly positive integral before it.

**Conclusion.** The centred price and factor histories exist as certified Itô integrals on two independent copies of the driver and yield positive conditional covariance of bounded strictly increasing marks at the stated times.

**Formal proof.** Calculate the ordered covariance by the shared integration prefix, add the independent Gaussian factor component, and apply the joint Gaussian conditional covariance theorem.

**Scope.** The marked pricing identity and the variation of exactly calibrated laws remain separate.

Lean declaration `DufetelleMath.MathematicalFinance.exists_twoFixing_earlyCorrelated_Ito_centre`
after `import DufetelleMath.MathematicalFinance.TwoFixingEarlyCorrelatedIto`. [Lean source](../DufetelleMath/MathematicalFinance/TwoFixingEarlyCorrelatedIto.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Effective rank bound for prescribed put strikes

`dfm.finance.fixed-put-strike-rank-bound` · Level A · Certified

**Hypotheses.** The main matrix is diagonal with entries at least m times the cell width delta. Every entry of the error is at most C times delta to the power three halves. The number of strikes times C times the square root of delta is strictly less than m.

**Conclusion.** The full block is invertible. Companion theorems supply compact smooth interpolating profiles at all prescribed distinct log strikes and integrate the lower bound for the weighted density against a nonnegative time cutoff.

**Formal proof.** Bound each row sum of absolute errors by the number of strikes times the entrywise bound, and apply strict row diagonal dominance.

**Scope.** The stochastic calculation of the entrywise error for the actual put-price Jacobian is a separate premise.

Lean declaration `DufetelleMath.MathematicalFinance.det_ne_zero_of_fixedStrike_smile_remainder`
after `import DufetelleMath.MathematicalFinance.FixedStrikeSmileRank`. [Lean source](../DufetelleMath/MathematicalFinance/FixedStrikeSmileRank.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### European payoff for a weighted variance clock

`dfm.finance.weighted-variance-curve-payoff` · Level A · Certified

**Hypotheses.** The weight is continuous and uniformly bounded.

**Conclusion.** The log-forward generator applied to the normalized payoff equals the physical variance rate times the weight.

**Formal proof.** Differentiate the exponentially weighted upper tail and its normalized primitive.

**Scope.** The generator identity can be integrated along a model once the corresponding Itô hypotheses hold.

Lean declaration `DufetelleMath.MathematicalFinance.weightedVarianceCurvePayoff_generator`
after `import DufetelleMath.MathematicalFinance.LogSpotOccupationPotential`. [Lean source](../DufetelleMath/MathematicalFinance/LogSpotOccupationPotential.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact first and second terminal price remainders on the periodic branch

`dfm.pde.periodic-lsv-terminal-payoff-taylor-bounds` · Level A · Certified

**Hypotheses.** Take a segment in the open analytic branch with second and third derivative bounds, and a bounded linear payoff applied to its renormalized periodic terminal trace.

**Conclusion.** The price remainder bounds are the state Taylor bounds with factors 1/2 and 1/6 times the payoff and trace operator norms.

**Formal proof.** Pass the Taylor expression through the bounded linear observation and apply its operator norm estimate.

**Scope.** The payoff is a bounded functional of the terminal Sobolev trace.

Lean declaration `DufetelleMath.MathematicalFinance.periodicTerminalPayoff_taylor_segment_remainders`
after `import DufetelleMath.MathematicalFinance.PeriodicAnalyticTerminalPayoff`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicAnalyticTerminalPayoff.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact localized conditional variance chart on a noncompact fibre

`dfm.finance.noncompact-localized-variance-chart` · Level A · Certified

**Hypotheses.** The variance perturbation vanishes outside the active price set and has contrast below one. The cutoff is one on that set, where the nonnegative integrable density has strictly positive fibre mass.

**Conclusion.** The return is bounded by the variance contrast and vanishes outside the active set. The localized formula agrees with the actual conditional moment on positive-mass fibres and yields exact normalization.

**Formal proof.** Bound the true weighted mean by the contrast on active fibres, use vanishing of its numerator elsewhere, and integrate the resulting multiplier with its exact denominator.

**Scope.** This chart identity is separate from a nonlinear solution or a parabolic inverse.

Lean declaration `DufetelleMath.MathematicalFinance.noncompactLocalizedMoment_exact`
after `import DufetelleMath.MathematicalFinance.NoncompactLocalizedVarianceChart`. [Lean source](../DufetelleMath/MathematicalFinance/NoncompactLocalizedVarianceChart.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact positive inversion of finite diffusion quote calendars

`dfm.finance.adaptive-diffusion-calendar-positive-inverse` · Level A · Certified

**Hypotheses.** The direct coefficient and target of each maturity are positive. All integrated linear and square-root kernels are nonnegative.

**Conclusion.** The positive finite leverage calendar is unique and calibrates every target exactly. The companion continuity theorem applies to continuous positive quote paths and continuous earlier-cell coefficients.

**Formal proof.** Each scalar row starts at zero and increases by at least the direct coefficient times each positive leverage increment. Solve in chronological order and use well-founded induction for uniqueness.

**Scope.** The coefficients are given. In the diffusion application their identification with the integrated kernels and convergence as the calendar is refined are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.existsUnique_adaptiveDiffusionCalendar_of_nonneg_kernels`
after `import DufetelleMath.MathematicalFinance.AdaptiveDiffusionCalendar`. [Lean source](../DufetelleMath/MathematicalFinance/AdaptiveDiffusionCalendar.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact price defect after a finite observed quote shock

`dfm.finance.adaptive-diffusion-observed-shock-defect` · Level A · Certified

**Hypotheses.** The relative leverage shocks remain in the positive square-root chart, the price and quote rows use the given integrated kernels, and the adjoint pairs the linearized rows.

**Conclusion.** The signed price defect equals the sum of the exact quadratic and square-root remainders with the price kernels corrected by the adjoint. Companion estimates bound it by a uniform radius or by directional quadratic weights.

**Formal proof.** Expand the square root with its exact quadratic remainder. Subtract the adjoint-weighted quote rows and cancel the linear part. Bound each pair by allocated square terms and apply the finite weighted Cauchy inequality to the directional comparison system.

**Scope.** The exact identity assumes the adjoint equation and the observed calibration rows. The directional estimate uses componentwise domination by the positive triangular comparison system.

Lean declaration `DufetelleMath.MathematicalFinance.observedShock_exact_price_defect`
after `import DufetelleMath.MathematicalFinance.ObservedShockCertificate`. [Lean source](../DufetelleMath/MathematicalFinance/ObservedShockCertificate.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact rational certificate for the calibrated tree tangent-price error

`dfm.finance.checked-calibrated-tree-tangent-price` · Level A · Certified

**Hypotheses.** Finite reference fibre weights are nonnegative and normalized, the variance multiplier has unit conditional mean and the stated contrast, and the market shocks and transition multipliers satisfy their budgets. The rational recurrence completes.

**Conclusion.** The tangent price is the derivative of the exact reweighted price at the reference, and its error is at most the computed terminal remainder budget times the absolute reference payoff.

**Formal proof.** Differentiate the conditional movement ratio. Bound the exact path likelihood and its remainder after each step, then show that a successful rational check supplies precisely the required prefix bounds.

**Scope.** Reference fibre weights are inputs. The runtime comparison of the published scenarios depends on their original experiment data.

Lean declaration `DufetelleMath.MathematicalFinance.checked_calibratedTree_tangent_price`
after `import DufetelleMath.MathematicalFinance.CheckedCalibratedTreePrice`. [Lean source](../DufetelleMath/MathematicalFinance/CheckedCalibratedTreePrice.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact second density score of a smooth Gaussian terminal transport

`dfm.finance.smooth-gaussian-second-density-score` · Level A · Certified

**Hypotheses.** A family of increasing terminal bijections is jointly C³ in a scalar control and the Gaussian coordinate, and its Gaussian Jacobian is strictly positive.

**Conclusion.** Differentiating the first density derivative on the scalar control line gives the density times the mixed flux score evaluated with the direction repeated.

**Formal proof.** Differentiate the terminal inverse identity and the first transport flux. Schwarz symmetry identifies the mixed partials of the terminal map and Jacobian.

**Scope.** The identity is pointwise on a control line. Integrated score bounds also require stochastic bounds for the transport derivatives.

Lean declaration `DufetelleMath.MathematicalFinance.hasDerivAt_smooth_gaussian_second_score`
after `import DufetelleMath.MathematicalFinance.GaussianTerminalSmoothScores`. [Lean source](../DufetelleMath/MathematicalFinance/GaussianTerminalSmoothScores.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact variance-clock calibration for the physical log-spot

`dfm.finance.variance-clock-calibrated-log-spot` · Level A · Certified

**Hypotheses.** The bounded positive spatial profile has two continuous derivatives and the dissipative sign, the observation weight and target have positive bounds, and the autonomous factor has the stated continuity and second-moment budgets. The initial log-spot is essentially bounded and adapted to the starting filtration.

**Conclusion.** A common driver yields a family of actual log-spot Itô solutions and a unique positive continuous height that realizes the prescribed weighted variance curve in that family.

**Formal proof.** Apply inverse Itô on planar compact stops, identify the finite-energy noise and cancel the profile derivative in the drift. The causal occupation fixed point then calibrates the resulting physical family.

**Scope.** The result concerns the family constructed on the given factor and driver. Differentiability, price-adjoint estimates and uniqueness across arbitrary weak laws require separate arguments.

Lean declaration `DufetelleMath.MathematicalFinance.existsUnique_varianceClock_calibration_for_logSpot`
after `import DufetelleMath.MathematicalFinance.VarianceClockCalibratedLamperti`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockCalibratedLamperti.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact variance-clock calibration from a common driver

`dfm.finance.variance-clock-calibration-from-driver` · Level A · Certified

**Hypotheses.** The factor is nonnegative, adapted and continuous, with a positive lower mean bound, an upper square-moment bound, and continuity in L1. The unit-clock driver and dissipative transformed coefficients satisfy the stated hypotheses, and the target and observation weight are bounded above and below by positive constants.

**Conclusion.** There is an adapted family of transformed paths with actual Itô forcing and a unique positive continuous height that matches the target weighted variance for that family after applying the inverse coordinate. The physical-profile corollary constructs the inverse and transformed drift from the spatial leverage.

**Formal proof.** Stop the common-driver noise, apply the dissipative path bound and the factor square budget, and transfer the resulting causal estimate to the occupation moment and weighted fixed point.

**Scope.** The result calibrates the inverse images of the transformed solutions. The original log-spot stochastic differential equation and differentiability of the calibrated height require separate proofs.

Lean declaration `DufetelleMath.MathematicalFinance.existsUnique_varianceClock_calibration_from_driver`
after `import DufetelleMath.MathematicalFinance.VarianceClockCalibratedLamperti`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockCalibratedLamperti.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit Gaussian reserve lower bound at fixed correlation

`dfm.finance.fixed-correlation-reserve-lower-bound` · Level A · Certified

**Hypotheses.** The normalized occupation has a positive lower first moment and a finite upper second moment. The reserve is positive with finite direct and inverse first moments, and its centre has finite first absolute moment.

**Conclusion.** The occupation-weighted Gaussian strike density has the explicit strictly positive lower bound obtained by discarding three tail events.

**Formal proof.** Obtain a lower probability bound for the occupation event by Cauchy–Schwarz. Markov inequalities bound the discarded tails. Lower-bound the Gaussian density on the remaining event and integrate.

**Scope.** The inputs are the normalized occupation, reserve and centre. Connecting them to the stochastic law and the actual price derivative requires the conditioning and differentiability of the physical model.

Lean declaration `DufetelleMath.MathematicalFinance.fixedCorrelation_truncated_reserve_positive`
after `import DufetelleMath.MathematicalFinance.FixedCorrelationReserveKernel`. [Lean source](../DufetelleMath/MathematicalFinance/FixedCorrelationReserveKernel.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Extremal coupon prices on a displaced quote rectangle

`dfm.finance.displaced-quote-rectangle` · Level A · Certified

**Hypotheses.** A differentiable calibrated price has negative sensitivity to the first quote and positive sensitivity to the second at every point of the rectangle.

**Conclusion.** Its minimum occurs at the high first and low second quote, and its maximum at the opposite corner.

**Formal proof.** Restrict the derivative to each coordinate segment, apply the mean value theorem and combine the two monotonicity bounds.

**Scope.** The differentiable branch and derivative signs are inputs throughout the complete rectangle.

Lean declaration `DufetelleMath.MathematicalFinance.displaced_coupon_range_of_rectangle`
after `import DufetelleMath.MathematicalFinance.DisplacedQuoteRectangle`. [Lean source](../DufetelleMath/MathematicalFinance/DisplacedQuoteRectangle.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Factorial recurrence for marked affine fibre moments

`dfm.finance.affine-fibre-moment-recurrence` · Level A · Certified

**Hypotheses.** The formal transform is the exponential of the affine logarithmic increment times its base Fourier coefficient.

**Conclusion.** All successive factorial coefficients satisfy the binomial recurrence from the marked affine transform.

**Formal proof.** Differentiate the formal exponential and apply Leibniz to the resulting product.

**Scope.** The identification with the transform of a diffusion is a separate analytic step.

Lean declaration `DufetelleMath.MathematicalFinance.factorialJet_affineFibreMomentSeries_succ`
after `import DufetelleMath.MathematicalFinance.AffineFibreMomentJets`. [Lean source](../DufetelleMath/MathematicalFinance/AffineFibreMomentJets.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Failure of bounded inversion for compactly supported spatial smile directions

`dfm.finance.terminal-smile-spatial-inverse-obstruction` · Level A · Certified

**Hypotheses.** The variance is positive and constant, the window begins at positive time and ends strictly before the fixing, and the cutoff is smooth and compactly supported with value one at the interior point.

**Conclusion.** For every proposed inverse bound there is a smooth compactly supported spatial direction with value one at that point whose entire normalized strike response is too small for the bound.

**Formal proof.** Differentiate a compactly supported sinusoidal primitive of order one over frequency. Integrate by parts against the Gaussian bridge kernel, whose spatial derivative has a uniform bound on the early window.

**Scope.** The response is the normalized Gaussian bridge integral. Justifying differentiation of the physical price under coefficient perturbations is a separate step.

Lean declaration `DufetelleMath.MathematicalFinance.terminalSmile_earlySpatial_no_bounded_inverse`
after `import DufetelleMath.MathematicalFinance.TerminalSmileEarlySpatialObstruction`. [Lean source](../DufetelleMath/MathematicalFinance/TerminalSmileEarlySpatialObstruction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Finite moments of the first and mixed nonlinear Gaussian density scores

`dfm.finance.nonlinear-gaussian-score-finite-moments` · Level A · Certified

**Hypotheses.** The reserved coordinate has standard Gaussian law, and the stated terminal jets and reciprocal Jacobian have all finite moments.

**Conclusion.** The two first relative scores and the mixed relative score have all finite moments under the physical law of the reserve and the background.

**Formal proof.** Use Hölder closure of finite moments under products to control each exact polynomial in the jets, reciprocal Jacobian and Gaussian coordinate.

**Scope.** The moment bounds of the terminal jets are inputs.

Lean declaration `DufetelleMath.MathematicalFinance.gaussian_transport_relative_scores_all_finite_moments`
after `import DufetelleMath.MathematicalFinance.GaussianTransportScoreMoments`. [Lean source](../DufetelleMath/MathematicalFinance/GaussianTransportScoreMoments.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Finite moments of the reciprocal terminal Jacobian for exp-OU clock cells

`dfm.finance.exp-ou-terminal-jacobian-inverse-moments` · Level A · Certified

**Hypotheses.** The exp-OU slices have centered Gaussian log laws with uniformly bounded variance. The measurable correlation weight is bounded and bounded away from zero. The terminal Jacobian satisfies the polynomial lower bound on a positive-length cell.

**Conclusion.** The reciprocal terminal Jacobian belongs to every finite positive moment space.

**Formal proof.** Use exact Gaussian exponential moments for weighted positive and negative clock-rate moments, pass to the cell mass by Jensen, Hölder and Fubini, then apply the reciprocal polynomial estimate.

**Scope.** The lower bound on the actual terminal flow is supplied by its separate reserved-coordinate theorem.

Lean declaration `DufetelleMath.MathematicalFinance.expOU_terminal_jacobian_inv_memLp`
after `import DufetelleMath.MathematicalFinance.VarianceClockJacobianMoments`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockJacobianMoments.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### First density score at a fixed terminal Gaussian image

`dfm.finance.nonlinear-gaussian-terminal-first-score` · Level A · Certified

**Hypotheses.** Each terminal map is an increasing order isomorphism with uniformly positive derivative. The terminal map and its Jacobian have the specified joint derivatives.

**Conclusion.** At a fixed terminal value, the derivative of the transported density is that density times the Gaussian integration-by-parts weight of the terminal direction divided by the Jacobian.

**Formal proof.** Differentiate the triangular inverse at fixed terminal value and then differentiate the density obtained by one-dimensional change of variables.

**Scope.** Terminal differentiability is supplied pointwise in the shock and Gaussian coordinates.

Lean declaration `DufetelleMath.MathematicalFinance.hasDerivAt_gaussianTerminal_density_height`
after `import DufetelleMath.MathematicalFinance.GaussianTerminalParameterInverse`. [Lean source](../DufetelleMath/MathematicalFinance/GaussianTerminalParameterInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### First-order expected occupation remainder on the variance clock

`dfm.finance.variance-clock-occupation-linearization` · Level A · Certified

**Hypotheses.** Two heights lie in a bounded nonnegative band. Their Lamperti paths have a fourth-moment coupling, the factor has a fixed-time fourth-moment budget, and the drift and observation profiles satisfy the stated derivative and Taylor bounds.

**Conclusion.** The expected occupation increment has an integrable linearized path term and a remainder bounded by the squared height distance and the square root of the fourth path-difference moment, with an explicit square-integrable weight.

**Formal proof.** Estimate the dissipative path remainder using the exact square of the height change in the time weight. Apply Cauchy–Schwarz to the weighted first-order observation error, controlling the product of the factor and its occupation by fixed-time fourth moments.

**Scope.** This is a fixed-date occupation expansion. The derivative as an operator between continuous calibration curves requires a uniform estimate and the differentiated fixed point.

Lean declaration `DufetelleMath.MathematicalFinance.varianceClock_heightOccupation_linearization_error_le`
after `import DufetelleMath.MathematicalFinance.VarianceClockOccupationVariation`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockOccupationVariation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Fixed-moment uniqueness in law at a prescribed price curve

`dfm.calibration.fixed-moment-law-uniqueness` · Level A · Certified

**Hypotheses.** Two weak log-price/factor solutions live on possibly different bases. The first is calibrated, the second uses the same fixed M, and both share the joint initial law and the prescribed log-price marginal for almost every positive time. Use the specified-law realization assumptions.

**Conclusion.** The distributions of the entire continuous (log-price, factor) paths agree.

**Formal proof.** Extend marginal equality to every time by continuity, realize both laws on the same common Brownian inputs, and apply the fixed-moment pathwise comparison.

**Scope.** A common price curve alone gives no equality of two independently chosen conditional moments.

Lean declaration `LSV.OriginalLSVCoefficientValues.fixed_moment_weak_uniqueness_at_price_curve`
after `import LSV.StrongExistence.FixedMomentLawUniqueness`. [Lean source](../LSV/StrongExistence/FixedMomentLawUniqueness.lean)

[Related Lean applications](../AI/Domains/MathematicalFinance.md)

### Fourth-moment budget for variance-clock differences on a common driver

`dfm.finance.variance-clock-ito-fourth-moment` · Level A · Certified

**Hypotheses.** The two Itô integrals use the same unit-clock driver and autonomous nonnegative continuous factor. The factor has uniformly bounded second moments at deterministic dates.

**Conclusion.** The expected fourth power of the supremum of the noise difference is at most 576 times the factor second-moment bound and the squared time energy of the height difference.

**Formal proof.** Apply scalar Itô to the fourth power on bounded stops and use the continuous Doob inequality and Hölder. Pass to the horizon by Fatou and bound the second moment of the common quadratic clock by Cauchy–Schwarz and Fubini.

**Scope.** The budget concerns the additive transformed noise. Differentiation of the occupied moment requires the path and variation estimates.

Lean declaration `DufetelleMath.MathematicalFinance.varianceClock_Ito_noise_difference_fourth_maximal`
after `import DufetelleMath.MathematicalFinance.VarianceClockItoFourthNoise`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockItoFourthNoise.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Frozen Gaussian laws of finite-energy factor-dependent Itô paths

`dfm.finance.frozen-factor-finite-energy-ito-laws` · Level A · Certified

**Hypotheses.** The factor and Gaussian unit-clock driver live on a product space. The countable family of integrands is jointly measurable and bounded on each factor fiber. The original finite-energy integrals have almost surely continuous paths.

**Conclusion.** For almost every factor fiber, the actual paths equal the corresponding deterministic-integrand Gaussian Itô paths simultaneously at every time.

**Formal proof.** Lift martingale identities to the product filtration, identify bounded predictable averages on each fiber and remove the bounds by square-energy approximation and continuous versions.

**Scope.** The theorem concerns the independent-driver integrals on a product representation and a countable family of controls.

Lean declaration `LSV.OriginalLSVCoefficientValues.exists_finiteEnergy_factor_Ito_frozen_gaussian_versions`
after `import DufetelleMath.MathematicalFinance.FrozenFactorItoFiberLaw`. [Lean source](../DufetelleMath/MathematicalFinance/FrozenFactorItoFiberLaw.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Full rank for an individual strike selection from finite put strips

`dfm.finance.full-rank-puts-on-finite-grid` · Level A · Certified

**Hypotheses.** In each zone a sensitivity row is a finite weighted sum of individual strike rows. The square matrix of the resulting rows has nonzero determinant.

**Conclusion.** There is a choice of one strike from each zone for which the matrix of individual rows has nonzero determinant.

**Formal proof.** Expand the determinant by multilinearity in every row. Every term uses one strike from each of the specified zones.

**Scope.** The result assumes invertibility of the finite strip matrix. The quantitative approximation from continuous strikes and the price sensitivity formulas concern separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.exists_full_rank_puts_on_grid`
after `import DufetelleMath.MathematicalFinance.SmilePutSelection`. [Lean source](../DufetelleMath/MathematicalFinance/SmilePutSelection.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Gaussian reserve and continuous residual of deterministic Itô integrals

`dfm.finance.deterministic-ito-gaussian-terminal-reserve` · Level A · Certified

**Hypotheses.** The driver is a continuous Gaussian martingale with unit square compensator. The integrands are bounded and measurable, and the reserved terminal integrand has strictly positive energy.

**Conclusion.** The actual finite-energy Itô integrals admit a standard Gaussian terminal reserve independent of all continuous residual paths. The loading at each date is their integrated integrand product divided by the terminal standard deviation.

**Formal proof.** Construct jointly Gaussian elementary sums and pass to their quadratic-mean limits. Use the martingale property and Itô isometry for cross-covariances, then decode the projected coordinate family into continuous paths.

**Scope.** The integrands are deterministic. The result can be used on a fixed factor path after an identification of the conditional law.

Lean declaration `DufetelleMath.MathematicalFinance.exists_deterministic_Ito_terminal_reserve`
after `import DufetelleMath.MathematicalFinance.DeterministicItoGaussianReserve`. [Lean source](../DufetelleMath/MathematicalFinance/DeterministicItoGaussianReserve.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Gaussian splice preserving a translated observation

`dfm.finance.gaussian-window-splice` · Level A · Certified

**Hypotheses.** The reserved variance is positive and the payoff is measurable.

**Conclusion.** The exponential density tilt gives the expectation at the exactly translated observation.

**Formal proof.** Complete the square in the Gaussian density and use its law under a shift.

**Scope.** The law of the free interval and its independence assumptions are modeling inputs.

Lean declaration `DufetelleMath.MathematicalFinance.gaussianWindowSplice_integral_eq`
after `import DufetelleMath.MathematicalFinance.GaussianWindowSplice`. [Lean source](../DufetelleMath/MathematicalFinance/GaussianWindowSplice.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Heston–LSV calibrated weak existence

`dfm.calibration.heston-weak-existence` · Level A · Certified

**Hypotheses.** Use the local variance and CIR parameter records, including the Feller threshold. An arbitrary joint initial law must give a positive factor, every positive integer factor moment, all inverse moments of order 0<p<ν, and finite E[eˣ].

**Conclusion.** The solution uses the quotient y/M, has prescribed local-variance marginals and retains the original CIR law and instantaneous correlation. The true price martingale and positive-factor Sobolev properties are carried by this same solution.

**Formal proof.** Embed CIR into the common positive-factor construction and transfer its conditional quotient and Brownian identities to the Heston record.

**Scope.** Weak existence by itself supplies no unrestricted nonlinear uniqueness or solution on a prescribed Brownian base.

Lean declaration `LSV.Heston.heston_calibrated_weak_existence`
after `import LSV.MainTheorems.HestonCalibratedWeakExistence`. [Lean source](../LSV/MainTheorems/HestonCalibratedWeakExistence.lean)

[Related Lean applications](../Examples/Heston.lean)

### Heston–LSV with time-dependent parameters

`dfm.calibration.interval-heston` · Level A · Certified

**Hypotheses.** Assume Target and bounded positive Borel κ, θ, ξ with ξ bounded away from zero and Borel correlation uniformly below one in absolute value. The infimum ν of the simultaneous ratios 2κθ/ξ² is above one. The initial conditions are PositiveInitial at this index.

**Conclusion.** One calibrated Heston–LSV weak solution with positive variance paths, true price martingale and both Sobolev estimates for every 1 < r < 2ν/(ν + 1).

**Formal proof.** Realize the variance multiplier as y, verify the uniform boundary estimate from the pointwise ratios and specialize the positive-factor corollary with γ = 1 and ω = 0.

**Scope.** The ratio need not attain its infimum. This result uses a strict threshold and does not cover ν = 1.

Lean declaration `LSV.Interval.Corollaries.heston_calibrated_weak_existence`
after `import LSV.Corollaries.Heston`. [Lean source](../LSV/Corollaries/Heston.lean)

[Related Lean applications](../verification/CorollaryAxioms.lean)

### Higher height and reserve variations of the variance-clock flow

`dfm.finance.variance-clock-higher-height-jets` · Level A · Certified

**Hypotheses.** A jointly C³ Lamperti path solves the reserved variance-clock integral equation with an affine height perturbation and affine residual input.

**Conclusion.** The second height variation and the two third-order mixed variations satisfy linear Volterra equations with the original damping and explicit sources.

**Formal proof.** Differentiate the height and reserve equations along the two scalar coordinates. The weight derivatives are 2ukV and 2k²V. The additive and reserve loadings have zero second height derivative.

**Scope.** The equations hold pathwise. The integrated second-score estimate requires joint moment bounds for the sources under the physical law of the fixing grid.

Lean declaration `DufetelleMath.MathematicalFinance.varianceClock_affine_higher_height_jet_equations`
after `import DufetelleMath.MathematicalFinance.VarianceClockHigherHeightJets`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockHigherHeightJets.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Independent Gaussian reserves and exact loadings on deterministic variance-clock cells

`dfm.finance.variance-clock-cell-gaussian-reserves` · Level A · Certified

**Hypotheses.** The driver is a continuous Gaussian martingale with unit square compensator. The disjoint clock cells have positive clock mass, and their measurable clock rate and heights are bounded.

**Conclusion.** The reserves have the product standard Gaussian law and are independent of all continuous residual paths. Each cell noise loads only on its own reserve, with the exact cumulative height-weighted clock coefficient.

**Formal proof.** Orthogonalize the actual deterministic Itô family against its reserve coordinates. Disjoint supports annul every off-cell covariance, and the bilinear Itô isometry gives the on-cell clock loading.

**Scope.** The clock and heights in this theorem are deterministic. The identification of the conditional variance-clock path law is a separate step.

Lean declaration `DufetelleMath.MathematicalFinance.exists_varianceClock_cell_gaussian_reserves`
after `import DufetelleMath.MathematicalFinance.VarianceClockCellGaussianReserves`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockCellGaussianReserves.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Independent conditional Gaussian reserves of actual factor-dependent Itô integrals

`dfm.finance.factor-ito-conditional-gaussian-reserves` · Level A · Certified

**Hypotheses.** The factor and Gaussian driver live on a product space. The actual continuous Itô integrals have finite energy and form a countable family with fiberwise bounded coefficients. The reserved coefficients are orthogonal on each factor fiber and have positive energy almost surely.

**Conclusion.** The reserve vector has the product standard Gaussian law and is independent of the factor and all continuous residual paths jointly. The loading on each reserve is computed by the integrated product of the frozen coefficients.

**Formal proof.** Identify the integrals on almost every factor fiber, project the joint Gaussian family, reconstruct measurable residual paths and lift the constant Gaussian reserve law and fiber independence to the product.

**Scope.** The theorem concerns a supplied actual Itô family on the independent product representation.

Lean declaration `DufetelleMath.MathematicalFinance.exists_factor_Ito_orthogonal_reserves`
after `import DufetelleMath.MathematicalFinance.FactorItoConditionalReserves`. [Lean source](../DufetelleMath/MathematicalFinance/FactorItoConditionalReserves.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Integrable lower scale-speed test for the singular CIR drift

`dfm.finance.singular-cir-scale-speed-boundary` · Level A · Certified

**Hypotheses.** The negative singular drift contributes a strictly positive scale damping parameter and positive power.

**Conclusion.** The nonconstant part of the lower Feller scale-speed test is integrable over every finite nonnegative level interval.

**Formal proof.** Differentiate the rescaled density, identify the exact scale ratio by L’Hôpital, and extend the integrand continuously by zero.

**Scope.** This result certifies the test integrand. A diffusion accessibility theorem supplies the stochastic boundary conclusion.

Lean declaration `DufetelleMath.MathematicalFinance.singularCIRScale_boundary_integrable`
after `import DufetelleMath.MathematicalFinance.CIRSingularScale`. [Lean source](../DufetelleMath/MathematicalFinance/CIRSingularScale.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Integrated modulus of the complex volatility Gaussian kernel

`dfm.finance.complex-volatility-gaussian-envelope` · Level A · Certified

**Hypotheses.** The volatility multiplier stays in a disk of radius less than one half about one. The integrated variance and the conditional Gaussian variance coefficient are positive.

**Conclusion.** The integrated modulus is bounded by an explicit disk prefactor times the exponential of a sum of the squared score divided by integrated variance and a multiple of integrated variance.

**Formal proof.** Complete the square in the real part of the Gaussian exponent, integrate the real Gaussian, then bound the multiplier and the imaginary mean on the disk.

**Scope.** The estimate is applied before averaging over the factor.

Lean declaration `DufetelleMath.MathematicalFinance.integral_norm_complexVolatilityGaussianKernel_le`
after `import DufetelleMath.MathematicalFinance.ComplexVolatilityGaussian`. [Lean source](../DufetelleMath/MathematicalFinance/ComplexVolatilityGaussian.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Inverse covariance bound for a fixing cell

`dfm.finance.fixing-malliavin-cell-covariance` · Level A · Certified

**Hypotheses.** The cell has positive integrated variance, a positive leverage floor, a uniform correlation band strictly inside one in magnitude, and a positive, bounded flow Jacobian.

**Conclusion.** The cell covariance is positive and its reciprocal is bounded by the squared Jacobian bound divided by the product of the integrated variance, the leverage floor and the independent variance fraction.

**Formal proof.** Compare the covariance integrand pointwise and take reciprocals after integration.

**Scope.** The estimate uses the supplied pathwise bounds and integrability of the cell covariance.

Lean declaration `DufetelleMath.MathematicalFinance.fixingCellMalliavinVariance_reciprocal_le`
after `import DufetelleMath.MathematicalFinance.FixingMalliavinWeights`. [Lean source](../DufetelleMath/MathematicalFinance/FixingMalliavinWeights.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Joint smoothness of the reserved Gaussian variance-clock flow

`dfm.finance.variance-clock-reserved-flow-smoothness` · Level A · Certified

**Hypotheses.** The scalar drift is dissipative, bounded, Lipschitz and of finite differentiability order. The height and the residual additive path are smooth at the same order, and the variance factor is a nonnegative continuous path.

**Conclusion.** The Lamperti equation with the variance-clock loading has that differentiability order jointly in the control parameters and Gaussian coordinate.

**Formal proof.** Lift the drift composition to continuous paths. The path linearization is the identity plus a bounded Volterra operator with a continuous inverse by linear Volterra uniqueness and existence. Apply the Banach implicit-function theorem to the continuous solution.

**Scope.** The theorem is pathwise. Probabilistic moment bounds and price differentiation require further estimates.

Lean declaration `DufetelleMath.MathematicalFinance.exists_contDiff_varianceClock_reserved_flow`
after `import DufetelleMath.MathematicalFinance.VarianceClockReservedGaussianSmooth`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockReservedGaussianSmooth.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Jointly measurable Lamperti terminal transports and conditional densities

`dfm.finance.measurable-variance-clock-terminal-flow` · Level A · Certified

**Hypotheses.** The continuous cell data are measurable in the background and satisfy the dissipative clock, height and mass bounds.

**Conclusion.** The terminal transports, Jacobians, inverses and transition densities are jointly measurable. The terminals retain the polynomial lower Jacobian bound.

**Formal proof.** Identify the reserved parametrizations with the continuous solution operator using dissipative uniqueness. Use monotonicity for inverse preimages and measurable limits of difference quotients for the Jacobian.

**Scope.** The data describe cells of a fixed deterministic duration after conditioning.

Lean declaration `DufetelleMath.MathematicalFinance.exists_measurable_varianceClock_reserved_terminal_family`
after `import DufetelleMath.MathematicalFinance.VarianceClockConditionalTerminalFlow`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockConditionalTerminalFlow.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Jointly measurable kernel for the variance-clock differential

`dfm.finance.variance-clock-joint-causal-kernel` · Level A · Certified

**Hypotheses.** A differential on continuous curves satisfies a square-root prefix energy bound.

**Conclusion.** A jointly measurable kernel represents every fixing-time evaluation. Its rows have uniform L² norm and vanish after the fixing date.

**Formal proof.** Extend the differential to L². Use Riesz on each prefix and reconstruct a jointly measurable representative of the resulting Hilbert-space field.

**Scope.** The uniform row norm is controlled by the supplied prefix energy constant.

Lean declaration `DufetelleMath.MathematicalFinance.exists_varianceClock_joint_causal_kernel`
after `import DufetelleMath.MathematicalFinance.VarianceClockCausalKernel`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockCausalKernel.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Local C¹,¹ calibration for a variance clock on a common stochastic driver

`dfm.finance.variance-clock-driver-calibration-local-c11` · Level A · Certified

**Hypotheses.** The unit-clock driver and the continuous autonomous factor satisfy the stated measurability, continuity and moment budgets. The transformed drift and observation weight satisfy the stated derivative bounds, and the target curve is strictly positive.

**Conclusion.** The common driver constructs a continuous adapted Lamperti family. In a neighborhood of every strictly positive target, the unique positive height calibrates the occupation curve and depends on the target with a locally Lipschitz Fréchet derivative.

**Formal proof.** Construct the family with finite-energy Itô forcing. Combine the causal second-moment coupling and uniform fourth-moment occupation remainder, then apply the positive root and weighted fixed-point differentiation results.

**Scope.** The profiles in this theorem are expressed in Lamperti coordinates. The derivative of a payoff price and its adjoint are separate results.

Lean declaration `DufetelleMath.MathematicalFinance.exists_varianceClock_calibration_localC11_from_driver`
after `import DufetelleMath.MathematicalFinance.VarianceClockCommonDriverCalibrationC11`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockCommonDriverCalibrationC11.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Local C¹,¹ calibration of weighted realized variance

`dfm.finance.variance-clock-weighted-realized-variance-calibration` · Level A · Certified

**Hypotheses.** The physical observation weight and spatial leverage have positive contrast and bounded derivatives. The autonomous factor, unit-clock driver and essentially bounded initial log-spot satisfy the physical calibration hypotheses.

**Conclusion.** A neighborhood of every positive continuous target has a unique calibrated height on the physical log-spot family, with locally Lipschitz derivative for the weighted realized-variance moment.

**Formal proof.** Compute the first two derivatives and contrast bounds of the observation product w h². Apply the physical log-spot calibration theorem to this product.

**Scope.** The theorem concerns calibration of the occupied variance curve. Price variations and an adjoint for other payouts are separate results.

Lean declaration `DufetelleMath.MathematicalFinance.exists_weightedRealizedVariance_calibration_localC11_for_logSpot`
after `import DufetelleMath.MathematicalFinance.VarianceClockWeightedVarianceCalibrationC11`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockWeightedVarianceCalibrationC11.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Local variance risk density on the smooth periodic core

`dfm.pde.periodic-lsv-local-variance-risk-density` · Level A · Certified

**Hypotheses.** Take a smooth periodic adjoint test and a smooth local variance direction depending on the price coordinate.

**Conclusion.** The spatial source pairing equals the price integral of the direction times the fibre-averaged risk density in equation (7).

**Formal proof.** Integrate the diagonal and mixed price fluxes by parts and take the price-only direction outside the factor integral.

**Scope.** The displayed pairing concerns one smooth spatial slice.

Lean declaration `DufetelleMath.MathematicalFinance.tangentLocalVarianceSource_pairing`
after `import DufetelleMath.MathematicalFinance.PeriodicTangentSpatialAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicTangentSpatialAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Locally C¹,¹ calibration of the physical log-spot family

`dfm.finance.variance-clock-physical-calibration-local-c11` · Level A · Certified

**Hypotheses.** The autonomous factor and the unit-clock driver satisfy the moment and continuity conditions. The bounded positive spatial profile and physical observation weight satisfy the given derivative bounds, with the dissipativity sign. The initial log-spot is essentially bounded.

**Conclusion.** The constructed family solves the physical log-spot Itô equation. It has a unique positive continuous calibrated height near each strictly positive target curve, with a locally Lipschitz Fréchet derivative.

**Formal proof.** Transfer the profile bounds to Lamperti coordinates and apply the common-driver calibration theorem. The inverse Itô formula on exhausting stops identifies the original physical drift and noise.

**Scope.** The theorem uses the physical occupation weight as a profile. Payoff differentiation and price adjoints are separate results.

Lean declaration `DufetelleMath.MathematicalFinance.exists_varianceClock_calibration_localC11_for_logSpot`
after `import DufetelleMath.MathematicalFinance.VarianceClockPhysicalCalibrationC11`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockPhysicalCalibrationC11.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Locally Lipschitz derivative of the dissipative Lamperti flow

`dfm.finance.dissipative-lamperti-flow-derivative` · Level A · Certified

**Hypotheses.** The deterministic flow has nonnegative continuous weights. The bounded dissipative profile and its continuous derivative satisfy uniform Lipschitz and derivative bounds.

**Conclusion.** The flow has a Fréchet derivative within the nonnegative weights. Its operator norm varies Lipschitz continuously on sets with a bounded base weight.

**Formal proof.** Solve the linearized Volterra equation, estimate the first-order remainder by Taylor and dissipative comparison, and compare the two linear response equations.

**Scope.** The result concerns the deterministic solution map in the additive input and time weight. The stochastic calibration requires separate estimates for the moments of these inputs.

Lean declaration `DufetelleMath.MathematicalFinance.exists_dissipativeLamperti_lipschitz_frechetVariation`
after `import DufetelleMath.MathematicalFinance.DissipativeLampertiFlowDerivative`. [Lean source](../DufetelleMath/MathematicalFinance/DissipativeLampertiFlowDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Locally Lipschitz derivative of the exact variance-clock calibration

`dfm.finance.variance-clock-calibration-local-c11` · Level A · Certified

**Hypotheses.** The target and occupied moment have positive bounds. The occupied moment satisfies a causal square-integral estimate and a uniform quadratic expansion with respect to height on an admissible band.

**Conclusion.** The unique positive calibrated height is Fréchet differentiable on a target ball. Its derivative is Lipschitz on the concentric quarter ball in the uniform norm.

**Formal proof.** Use the exact square-root increment, conjugate by the exponential norm and bound the feedback derivative by the causal contraction coefficient. The fixed-point inverse transfers the uniform quadratic remainder to the calibrated height.

**Scope.** The occupation assumptions are inputs to this calibration theorem. The law and price adjoint require separate model estimates.

Lean declaration `DufetelleMath.MathematicalFinance.exists_weightedVarianceCurve_calibration_localC11`
after `import DufetelleMath.MathematicalFinance.VarianceClockCausalCalibrationC11`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockCausalCalibrationC11.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Mass conservation for the centered periodic LSV equation

`dfm.pde.periodic-lsv-mass-conservation` · Level A · Certified

**Hypotheses.** Take a perturbation with zero initial trace that solves the centered nonlinear periodic residual equation.

**Conclusion.** The spatial integral of the perturbation vanishes at every time, including both endpoints of the cylinder.

**Formal proof.** Identify the zero Fourier coefficient with the spatial integral. Each source term has zero coefficient because it contains a spatial derivative. Apply the scalar bounded linear map to the time primitive and use the continuous trace.

**Scope.** The spatial measure is the cell measure on the unit torus. The conserved mass of the perturbed reference is inherited from the reference density.

Lean declaration `DufetelleMath.MathematicalFinance.periodicRecalibration_mass_increment_eq_zero`
after `import DufetelleMath.MathematicalFinance.PeriodicNonlinearMass`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicNonlinearMass.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Measurable payoff fragments with several thresholds in a quote cell

`dfm.finance.butterfly-multiple-breakpoint-fragments` · Level A · Certified

**Hypotheses.** Use a finite portfolio of puts and digital jumps, an affine baseline hedge and a price in a half-open grid cell.

**Conclusion.** A finite measurable selector computes the nearest fragment endpoints. The residual is the affine interpolation of the actual lower reward and the left upper reward.

**Formal proof.** Select the closest thresholds on either side, prove their values have the prescribed limits, and use mass and first-moment preservation of the barycentric weights.

**Scope.** The result constructs fragments in an individual quote cell. A full grid program includes row charges and physical columns.

Lean declaration `DufetelleMath.MathematicalFinance.ButterflyColumns.CellBreakpoint.sum_payoff_sub_affine_on_selected_fragment`
after `import DufetelleMath.MathematicalFinance.ButterflyMultipleBreakpoints`. [Lean source](../DufetelleMath/MathematicalFinance/ButterflyMultipleBreakpoints.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Mesh bound for marked-source errors and their complex differentials

`dfm.finance.dense-realized-calendar-risk-transfer` · Level A · Certified

**Hypotheses.** An error map is complex differentiable on the market ball, continuous on its closure, and bounded on the sphere by M times the fixing mesh. The companion price estimate uses the stated causal marked-source envelope.

**Conclusion.** The differential norm at the center is bounded by the same mesh estimate divided by the radius. The price bound itself follows from the time envelope and grows at most linearly with mesh.

**Formal proof.** Bound each cell by its width times the integral of the envelope and sum the adjacent time integrals. Apply the scalar complex Cauchy estimate to the error along each unit direction.

**Scope.** The marked-increment identities and the uniform source and propagator bounds in the specified LSV branches are inputs to the mesh argument.

Lean declaration `DufetelleMath.MathematicalFinance.norm_dense_realizedCalendar_risk_of_ball`
after `import DufetelleMath.MathematicalFinance.DenseRealizedCalendar`. [Lean source](../DufetelleMath/MathematicalFinance/DenseRealizedCalendar.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Mixed relative density derivative for Gaussian terminal transport

`dfm.finance.nonlinear-gaussian-terminal-mixed-score` · Level A · Certified

**Hypotheses.** The terminal Jacobian is positive and the fixed-terminal inverse and variation fields obey the specified directional derivative identities.

**Conclusion.** The mixed relative density derivative is the Gaussian integration-by-parts weight of the mixed terminal flux divided by the terminal Jacobian.

**Formal proof.** Differentiate the first score multiplied by terminal density. Combine the resulting terms into the derivative of the flux containing the mixed response and the Gaussian weight of the product of first responses.

**Scope.** The result is pointwise at a fixed terminal value.

Lean declaration `DufetelleMath.MathematicalFinance.hasDerivAt_gaussianTransportDensity_mixed_score`
after `import DufetelleMath.MathematicalFinance.GaussianTransportMixedDerivative`. [Lean source](../DufetelleMath/MathematicalFinance/GaussianTransportMixedDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Mixed terminal transport score tested against compact pullbacks

`dfm.finance.terminal-smile-mixed-transport-score` · Level A · Certified

**Hypotheses.** The terminal transport has a smooth reciprocal derivative. The test and weighted variations are smooth, and the test pulled back by the transport has compact support.

**Conclusion.** The pair of first- and second-derivative test integrals equals the integral of the undifferentiated test against the mixed score numerator.

**Formal proof.** Use the reciprocal derivative to differentiate in the terminal coordinate. Apply integration by parts twice to the product of first variations and once to the mixed variation.

**Scope.** This is a weak identity for given transport variations. The active-window flow must be shown to provide those variations and to satisfy the physical occupation envelopes.

Lean declaration `DufetelleMath.MathematicalFinance.terminalSmile_transport_mixed_score_test`
after `import DufetelleMath.MathematicalFinance.TerminalSmileTransportScores`. [Lean source](../DufetelleMath/MathematicalFinance/TerminalSmileTransportScores.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Model-risk lower bound from paired market witnesses

`dfm.finance.model-risk-half-gap` · Level A · Certified

**Hypotheses.** Two witnesses share the observed quotes, and their values have an upper and lower bound, respectively.

**Conclusion.** At least one witness incurs absolute error at least half the gap between those bounds under any estimator based on the quotes.

**Formal proof.** Add the two absolute errors and bound their sum below by the value gap.

**Scope.** The theorem applies to any real-valued output, including a specified risk component. It requires the two witness bounds.

Lean declaration `DufetelleMath.MathematicalFinance.modelRisk_market_estimator_lower_bound`
after `import DufetelleMath.MathematicalFinance.ModelRiskLowerBound`. [Lean source](../DufetelleMath/MathematicalFinance/ModelRiskLowerBound.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Occupation bounds for higher variance-clock height and reserve variations

`dfm.finance.variance-clock-height-jet-budgets` · Level A · Certified

**Hypotheses.** A C³ reserved variance-clock path solves the affine height equation, the drift is dissipative, and the lower path variations and drift derivatives have the stated bounds.

**Conclusion.** Exact occupation polynomials bound the second height variation and the two higher mixed variations at every point of the cell.

**Formal proof.** The dissipative response integrates absolute source bounds. The three weights are controlled by total occupation, calendar energy, and the quadratic occupation weighted by the height direction.

**Scope.** The lower-jet bounds and the cell equation are supplied. Integrated pricing requires identifying the budgets with the conditional transports of the physical grid.

Lean declaration `DufetelleMath.MathematicalFinance.varianceClock_affine_higher_height_jet_budgets`
after `import DufetelleMath.MathematicalFinance.VarianceClockHigherHeightJets`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockHigherHeightJets.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Order-two terminal smile multiplier

`dfm.finance.terminal-smile-frequency-bounds` · Level A · Certified

**Hypotheses.** The constant volatility is nonzero and the activation date is positive and precedes maturity.

**Conclusion.** The full-window bridge multiplier is comparable to the reciprocal of one plus the square of frequency.

**Formal proof.** Compare the time-dependent bridge variance to two constant-rate exponential profiles and integrate their explicit bounds.

**Scope.** Identification of this multiplier with the price derivative and its action on Sobolev spaces are separate obligations.

Lean declaration `DufetelleMath.MathematicalFinance.terminalSmileMultiplier_frequency_bounds`
after `import DufetelleMath.MathematicalFinance.TerminalSmileMultiplier`. [Lean source](../DufetelleMath/MathematicalFinance/TerminalSmileMultiplier.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Pathwise uniqueness for planar equations with a fixed conditional moment

`dfm.calibration.fixed-moment-pathwise-uniqueness` · Level A · Certified

**Hypotheses.** Use the fixed planar coefficients, local one-sided drift and diffusion comparisons in the theorem, a common Brownian base and equal joint initial states.

**Conclusion.** The continuous paths of the two solutions agree almost surely.

**Formal proof.** Rotate the correlated drivers, take a common compact exit, and apply the stopped quadratic difference identity with the signed drift term and covariance before Gronwall.

**Scope.** Both equations use the same coefficient field and the same conditional moment.

Lean declaration `DufetelleMath.MathematicalFinance.fixed_conditional_moment_pathwise_uniqueness`
after `import LSV.StrongExistence.FixedMomentRealization`. [Lean source](../LSV/StrongExistence/FixedMomentRealization.lean)

[Related Lean applications](../AI/Domains/MathematicalFinance.md)

### Periodic calibrated path-law uniqueness against an entropy competitor

`dfm.calibration.periodic-path-law-uniqueness` · Level A · Certified

**Hypotheses.** Supply the positive classical comparator and the periodic entropy-admissible stochastic competitor in the signature, with common initial density and the required correlated stochastic integral certificates.

**Conclusion.** The two continuous path laws agree on the torus in the specified comparison.

**Formal proof.** Use weak–strong entropy uniqueness to identify one-time laws and occupation, identify their moments on that common measure, and transfer the competing Itô equations to a fixed-moment comparison.

**Scope.** Spatial periodicity and the specified entropy and stochastic certificates are essential to this scope.

Lean declaration `LSV.ClassicalCalibratedPeriodicSolution.comparator_entropy_path_law_eq`
after `import LSV.StrongExistence.PeriodicEntropyCorrelatedUniqueness`. [Lean source](../LSV/StrongExistence/PeriodicEntropyCorrelatedUniqueness.lean)

[Related Lean applications](../AI/Domains/MathematicalFinance.md)

### Physical admissibility in the periodic state and data norm

`dfm.pde.periodic-lsv-positive-perturbation-margin` · Level A · Certified

**Hypotheses.** Take an admissible reference with a positive margin and embed the coefficient increments contractively in the time algebra.

**Conclusion.** Increments bounded by half the margin in the combined norm preserve strict positivity of the density, local variance, factor variance and factor volatility, and keep the correlation in the open unit interval in absolute value.

**Formal proof.** Bound the evaluations of each perturbation by the contractive embedding and use the scalar half-margin inequalities. A separate compactness argument provides a positive common margin for a pointwise admissible reference.

**Scope.** The bounds are pointwise on the periodic time cylinder and do not require the perturbed fields to solve the equation.

Lean declaration `DufetelleMath.MathematicalFinance.periodicSumIncrements_eval_admissible`
after `import DufetelleMath.MathematicalFinance.PeriodicPhysicalAdmissibility`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicPhysicalAdmissibility.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical admissibility of the analytic periodic short-time solution

`dfm.pde.periodic-lsv-admissible-short-time-branch` · Level A · Certified

**Hypotheses.** Use the smooth strictly positive unit-periodic physical fields, a positive horizon, and a uniform strict correlation bound.

**Conclusion.** The short analytic branch has strictly positive density, local and factor variances, and factor volatility, and correlation magnitude below one throughout the closed data ball.

**Formal proof.** The auxiliary radius lies below a compact reference half-margin. Exact restriction of all six coordinates transfers the evaluation inequalities to the short time algebra.

**Scope.** The result constructs a physically admissible solution in the periodic Sobolev graph. Path-law identification is separate.

Lean declaration `DufetelleMath.MathematicalFinance.exists_admissible_analytic_periodicShortTimeRecalibration_fromInitial`
after `import DufetelleMath.MathematicalFinance.PeriodicShortTimeBranch`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicShortTimeBranch.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Pointwise differential of the Dupire variance quotient

`dfm.numerics.dupire-pointwise-differential` · Level A · Certified

**Hypotheses.** The strike and the second strike derivative of the call price are strictly positive.

**Conclusion.** The line derivative in a direction of time and strike derivatives is the quotient-rule expression of the manuscript.

**Formal proof.** Differentiate the affine numerator and denominator and simplify the quotient rule.

**Scope.** The inputs are the two price derivatives at a fixed point. Extending this map on a Banach space of price surfaces is a separate construction.

Lean declaration `DufetelleMath.MathematicalFinance.hasDerivAt_dupireVarianceFromJets`
after `import DufetelleMath.MathematicalFinance.ActiveQuoteReconstruction`. [Lean source](../DufetelleMath/MathematicalFinance/ActiveQuoteReconstruction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Poisson potential for the log-spot variance clock

`dfm.finance.log-spot-occupation-potential` · Level A · Certified

**Hypotheses.** The spatial occupation weight is continuous with compact support.

**Conclusion.** The log-spot generator applied to the potential is minus the spatial weight times the instantaneous clock speed.

**Formal proof.** Differentiate the lower integral and the exponential upper tail. The boundary terms cancel in the first derivative.

**Scope.** This is a deterministic generator identity. A separate estimate bounds the potential for nonnegative weights.

Lean declaration `DufetelleMath.MathematicalFinance.logSpotOccupationPotential_generator`
after `import DufetelleMath.MathematicalFinance.LogSpotOccupationPotential`. [Lean source](../DufetelleMath/MathematicalFinance/LogSpotOccupationPotential.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Polynomial Jacobian bound for the reserved Gaussian terminal flow

`dfm.finance.variance-clock-reserved-gaussian-terminal-flow` · Level A · Certified

**Hypotheses.** The drift is dissipative, the height stays in a positive band, and the damping is dominated pointwise by a constant times the nonnegative speed of an independent clock with positive total mass.

**Conclusion.** The terminal map in the reserved Gaussian coordinate is an order isomorphism with the polynomial lower and square-root upper Jacobian bounds. Its inverse has the reciprocal derivative.

**Formal proof.** Differentiate the dissipative flow in the cumulative Gaussian direction. Write its response by variation of constants and compare the damping integrals after clock substitution.

**Scope.** The theorem concerns one deterministic conditional cell and a supplied Gaussian direction.

Lean declaration `DufetelleMath.MathematicalFinance.exists_varianceClock_reservedGaussian_terminal_flow`
after `import DufetelleMath.MathematicalFinance.VarianceClockReservedGaussianFlow`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockReservedGaussianFlow.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Polynomial pathwise bounds for the spatial jets of the reserved Lamperti flow

`dfm.finance.variance-clock-spatial-jet-bounds` · Level A · Certified

**Hypotheses.** A variance-clock Lamperti path is C³ in the reserve, its scalar dissipative drift has three continuous derivatives with bounded second and third derivatives, and the independent clock is positive on the cell.

**Conclusion.** The first three spatial derivatives are bounded by the stated polynomials in the square-root clock and total factor occupation, uniformly in the entering state and Gaussian reserve.

**Formal proof.** Differentiate the global cell equation three times. The same nonnegative coefficient damps each variation. Apply the exponential response kernel to the three finite-variation sources in increasing derivative order.

**Scope.** This is a pathwise bound. Moment estimates use the indicated moments of the clocks and reciprocal Jacobian.

Lean declaration `DufetelleMath.MathematicalFinance.varianceClock_reserved_spatial_jet_budget`
after `import DufetelleMath.MathematicalFinance.VarianceClockReservedSpatialJets`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockReservedSpatialJets.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positive Black–Scholes implied volatility coordinate for puts

`dfm.finance.black-scholes-put-implied-coordinate` · Level A · Certified

**Hypotheses.** The forward and strike are positive, and the undiscounted put price lies strictly between intrinsic value and the strike.

**Conclusion.** There is exactly one finite positive implied total standard deviation. The Black–Scholes derivative is strictly positive and gives the inverse derivative and the sensitivity per unit implied volatility at positive maturity.

**Formal proof.** Differentiate the normal CDF formula using the weighted density identity. The price is strictly increasing with endpoint limits equal to intrinsic value and the strike. Apply the intermediate-value and local inverse theorems.

**Scope.** The argument concerns the undiscounted put with forward and strike held fixed. Applying the coordinate to a model requires its price to lie in the stated interval.

Lean declaration `DufetelleMath.MathematicalFinance.existsUnique_forwardBlackScholesTotalDeviation`
after `import DufetelleMath.MathematicalFinance.BlackScholesVega`. [Lean source](../DufetelleMath/MathematicalFinance/BlackScholesVega.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positive covariance of two increasing payoff factors under Gaussian regression

`dfm.finance.two-fixing-gaussian-structural-covariance` · Level A · Certified

**Hypotheses.** The bridge is Gaussian with positive variance, the residual has a fixed independent probability law, the regression slope is positive, and each payoff factor is bounded and strictly increasing.

**Conclusion.** The two payoff factors have strictly positive covariance under the bridge and residual product representation.

**Formal proof.** Average the second payoff factor over the residual, preserving strict monotonicity, and use the covariance identity for two independent copies of the bridge.

**Scope.** The identification of the conditional law for the diffusion and the marked pricing variation require further arguments.

Lean declaration `DufetelleMath.MathematicalFinance.twoFixing_gaussianAffinePair_covariance_pos`
after `import DufetelleMath.MathematicalFinance.TwoFixingGaussianStructuralSensitivity`. [Lean source](../DufetelleMath/MathematicalFinance/TwoFixingGaussianStructuralSensitivity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positive factors under a local Feller bound

`dfm.calibration.interval-positive` · Level A · Certified

**Hypotheses.** Assume Target and the positive profile with diffusion s times the square root of the factor. The uniform local Feller index is at least ν > max(1, γ + ω). The joint law integrates the price, all positive integer factor powers and inverse powers of orders 0 < p < ν − 1, with positive initial factor.

**Conclusion.** One weak solution stays positive simultaneously in time and has all calibration and Sobolev conclusions for 1 < r < 2ν/(ν + max(1, γ + ω)).

**Formal proof.** Combine a direct and an inverse power before estimating the generator. Normalize their countable sum in the initial law and a common envelope. The dissipative term controls every inverse power of order below ν.

**Scope.** No assumption of autonomy or global affine comparison is needed. The endpoint exponent and nonlinear uniqueness are outside this conclusion.

Lean declaration `LSV.Interval.Corollaries.positive_factor_calibrated_weak_existence`
after `import LSV.Corollaries.Positive`. [Lean source](../LSV/Corollaries/Positive.lean)

[Related Lean applications](../verification/CorollaryAxioms.lean)

### Positive rank determinant for a conditional variance market

`dfm.finance.conditional-variance-quote-rank` · Level A · Certified

**Hypotheses.** Each cell occupation and conditional forward are positive and integrable. Total variance dominates a positive multiple of the current occupation and the conditional market has a Fréchet derivative.

**Conclusion.** Its Jacobian has zero entries above the diagonal, strictly positive entries on the diagonal and a strictly positive determinant.

**Formal proof.** Differentiate a conditional Black put along a single cell, use an integrable root-occupation bound and evaluate the triangular determinant.

**Scope.** The result applies to independent variance corrections. Identification with stochastic prices requires the conditional law.

Lean declaration `DufetelleMath.MathematicalFinance.conditionalVarianceQuoteCurve_jacobian_rank`
after `import DufetelleMath.MathematicalFinance.ConditionalBlackVariance`. [Lean source](../DufetelleMath/MathematicalFinance/ConditionalBlackVariance.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positive two-fixing covariance under Gaussian disintegration

`dfm.finance.two-fixing-gaussian-conditional-law` · Level A · Certified

**Hypotheses.** The observation and two marks are jointly Gaussian. The observation variance and the Schur-complement bridge variance and cross covariance are positive. The payoff factors are bounded and strictly increasing.

**Conclusion.** The covariance of the two payoff factors under the conditional mark law is strictly positive almost everywhere in the observation.

**Formal proof.** Orthogonalize the Gaussian marks to obtain independent bridge and residual coordinates. Identify the conditional law with the affine transformation of their product law, and apply the monotone Gaussian regression covariance bound.

**Scope.** The Brownian covariance calculation and differentiation of the marked pricing law are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.twoFixing_gaussian_condDistrib_covariance_pos`
after `import DufetelleMath.MathematicalFinance.TwoFixingGaussianConditionalLaw`. [Lean source](../DufetelleMath/MathematicalFinance/TwoFixingGaussianConditionalLaw.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Prescribed note risk across local calibration sections

`dfm.finance.unspanned-note-risk-from-augmented-inverse` · Level A · Certified

**Hypotheses.** The augmented market, including the note price, has a right inverse on an open neighborhood of the reference quote vector and note price.

**Conclusion.** Each continuous linear functional on market quotes is the exact local note-price derivative of a section through the same reference model. With quotes fixed, the augmented inverse also gives two calibrated models with distinct note prices.

**Formal proof.** Prescribe the note coordinate by an affine function of the quotes and compose with the augmented inverse. Use the openness of the range for a pure change in the note coordinate.

**Scope.** An augmented right inverse for the actual stochastic market is an input. Companion theorems quantify the Schur elimination error given its block bounds.

Lean declaration `DufetelleMath.MathematicalFinance.exists_calibration_section_with_prescribed_note_risk`
after `import DufetelleMath.MathematicalFinance.AutocallUnspannedRisk`. [Lean source](../DufetelleMath/MathematicalFinance/AutocallUnspannedRisk.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Price-only payoffs have zero sensitivity at fixed price marginal

`dfm.numerics.scalar-payoff-fixed-marginal` · Level A · Certified

**Hypotheses.** A family of model laws has the same scalar price marginal on a neighborhood of the parameter base point. The payoff is strongly measurable under that marginal.

**Conclusion.** The price-only payoff integral has zero Fréchet derivative in those parameters.

**Formal proof.** Write the integral under the common pushforward. The resulting local constant value has zero derivative.

**Scope.** The hypothesis fixes the entire marginal of the price observable of interest.

Lean declaration `DufetelleMath.MathematicalFinance.hasFDerivAt_pricePayoff_eq_zero_of_fixed_marginal`
after `import DufetelleMath.MathematicalFinance.ScalarRiskOrderedRemainder`. [Lean source](../DufetelleMath/MathematicalFinance/ScalarRiskOrderedRemainder.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Probability budget for crossing the put kink

`dfm.finance.put-slope-kink-crossing-budget` · Level A · Certified

**Hypotheses.** A probability measure supplies a band estimate at the strike and a fourth-moment estimate for the return perturbation.

**Conclusion.** The crossing event is bounded by the sum of the band budget and the inverse fourth-power remainder.

**Formal proof.** Contain the crossing in the band or a sufficiently large return displacement and apply Markov's inequality.

**Scope.** This result uses the supplied band and moment budgets. The payoff comparison requires the corresponding differentiability estimates.

Lean declaration `DufetelleMath.MathematicalFinance.measure_putKinkCrossing_le`
after `import DufetelleMath.MathematicalFinance.PutLogSlopeStability`. [Lean source](../DufetelleMath/MathematicalFinance/PutLogSlopeStability.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Product density of actual Lamperti fixings on an independent factor and driver space

`dfm.finance.factor-lamperti-fixings-density` · Level A · Certified

**Hypotheses.** The global Lamperti equation holds on a factor-driver product. The factor provides the initial condition, the correlated noise and the continuous variance clock. The independent noise and its supported cell integrals have finite-energy Itô certificates and the drift satisfies the dissipative clock bounds.

**Conclusion.** The joint law of the background and the successive actual Lamperti fixings has the product of their Gaussian terminal transition densities.

**Formal proof.** Identify the supported integrals with global increments, freeze the factor and use independent cell reserves. Translate the global equation to each cell and use dissipative uniqueness to identify the transitions.

**Scope.** The finite-energy integrals on the fixing cells are inputs. The theorem fixes the height and does not give bounds for the price derivative.

Lean declaration `DufetelleMath.MathematicalFinance.exists_factor_lamperti_fixings_density`
after `import DufetelleMath.MathematicalFinance.FactorLampertiFixingsDensity`. [Lean source](../DufetelleMath/MathematicalFinance/FactorLampertiFixingsDensity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Product density of nonlinear Gaussian fixing transitions with a measurable background

`dfm.finance.gaussian-terminal-fixing-grid-density` · Level A · Certified

**Hypotheses.** The reserve vector is independent of the background and has the product standard Gaussian law. Each cell map is a differentiable order isomorphism with positive Jacobian and the stated measurability.

**Conclusion.** The law of the background and all successive fixings has the product of the cell transition densities relative to the background law times Lebesgue measure.

**Formal proof.** Apply one-dimensional change of variable at every fixed history, append the resulting density to the joint history, and integrate the measurable family against the background law.

**Scope.** The theorem is formulated for a supplied independent Gaussian reserve vector and supplied terminal maps.

Lean declaration `DufetelleMath.MathematicalFinance.map_gaussian_fixings_with_background`
after `import DufetelleMath.MathematicalFinance.GaussianFixingsBackgroundDensity`. [Lean source](../DufetelleMath/MathematicalFinance/GaussianFixingsBackgroundDensity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Quantitative analytic branch of the centered periodic LSV residual

`dfm.pde.periodic-lsv-quantitative-recalibration-branch` · Level A · Certified

**Hypotheses.** Use the half-ball conditions for the four reference reciprocals and a positive bound B for the inverse of the periodic state residual derivative at zero.

**Conclusion.** The centered periodic residual has a unique perturbation in the closed state ball for each datum in the closed data ball. The branch is real analytic in the interior, satisfies the three derivative bounds and carries a residual error estimate.

**Formal proof.** Identify the reference state derivative of the centered residual with the parabolic state residual derivative, then apply the analytic branch theorem using the Cauchy bounds in the combined state and data norm.

**Scope.** The zero-rate correction assumes the source value at the reference. Positivity, mass and marginal calibration on the branch are separate obligations.

Lean declaration `DufetelleMath.MathematicalFinance.exists_analytic_periodicRecalibrationBranch`
after `import DufetelleMath.MathematicalFinance.PeriodicRecalibrationBranch`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicRecalibrationBranch.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Real factors of class G0 from the open-interval theorem

`dfm.calibration.interval-real` · Level A · Certified

**Hypotheses.** Assume Target, the real profile with positive bounded factor diffusion, one-sided quadratic drift control and uniform sub-Gaussian growth. The joint initial law integrates the price and some positive Gaussian exponential of the factor squared.

**Conclusion.** One calibrated weak solution has all open-interval conclusions, with both spatial Sobolev estimates for every 1 < r < 2.

**Formal proof.** A Gaussian potential with exponentially decreasing exponent gives the required bounds for every finite power. Apply the open-interval theorem once.

**Scope.** The law is selected. This statement does not give nonlinear uniqueness or the endpoint r = 2.

Lean declaration `LSV.Interval.Corollaries.real_calibrated_weak_existence`
after `import LSV.Corollaries.Real`. [Lean source](../LSV/Corollaries/Real.lean)

[Related Lean applications](../verification/CorollaryAxioms.lean)

### Recalibrated L² adjoint from admissible Borel price scores

`dfm.finance.admissible-borel-price-calibrated-adjoint` · Level A · Certified

**Hypotheses.** The sampled first scores respect linear combinations on the admissible ball. Their integrals have the calendar L² bound and the Borel price has a quadratic remainder on the ball. Calibration has the stated causal differential and quadratic remainder.

**Conclusion.** The actual price derivative is represented in calendar L². The unique backward solution yields the derivative of the recalibrated price, with a quadratic price remainder.

**Formal proof.** The integrated linear response on the ball extends by rescaling, preserving the L² bound. Use the backward adjoint for the causal calibration differential.

**Scope.** The moment estimates, physical payoff identity, and the calibration and Itô witnesses are supplied by the model.

Lean declaration `DufetelleMath.MathematicalFinance.exists_varianceClock_calibrated_Borel_price_adjoint_of_admissible_scores`
after `import DufetelleMath.MathematicalFinance.VarianceClockPriceScoreAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockPriceScoreAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Recalibrated adjoint of the actual variance-clock Borel grid price

`dfm.finance.actual-variance-clock-calibrated-borel-grid-adjoint` · Level A · Certified

**Hypotheses.** The admissible heights are represented by certified affine physical lines with a common base. The actual noise has the stated L⁴ budget and respects linear combinations on the admissible ball. The factor, reserve and calibration meet the stated moment and differentiability conditions.

**Conclusion.** The price of the actual fixings has a height derivative and a recalibrated derivative. The latter is represented by the unique solution of the backward calendar L² equation and gives a quadratic local remainder.

**Formal proof.** Use common Gaussian reserves to establish the actual Borel price remainder and score linearity. Transfer the admissible score to an L² height sensitivity and apply the causal backward adjoint.

**Scope.** The theorem takes the physical path and Itô certificates, moment bounds, linear noise relations, and calibration witnesses as inputs.

Lean declaration `DufetelleMath.MathematicalFinance.exists_actual_varianceClock_calibrated_Borel_grid_price_L2_adjoint`
after `import DufetelleMath.MathematicalFinance.ActualVarianceClockCalibratedBorelAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/ActualVarianceClockCalibratedBorelAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Recalibrated price adjoint with quadratic uniform remainder

`dfm.finance.variance-clock-calibrated-price-l2-adjoint` · Level A · Certified

**Hypotheses.** The calibrated height and the height price have quadratic local remainders. The height-price differential is bounded by the L² shock norm, and the occupation differential satisfies the causal estimate.

**Conclusion.** The derivative in the target variance curve is represented by the unique solution of the backward L² equation with diagonal 2uM. The recalibrated price has a local quadratic remainder in uniform norm.

**Formal proof.** Differentiate the calibration identity and identify its inverse linear map. Use Riesz for the height-price source, transpose the inverse, and compose the two Taylor bounds.

**Scope.** The L² bound and Taylor estimate of the given height-price differential are hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.exists_varianceClock_calibrated_price_L2_adjoint`
after `import DufetelleMath.MathematicalFinance.VarianceClockBackwardAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockBackwardAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Reciprocal conditional moment regularity

`dfm.calibration.reciprocal-moment-regularity` · Level A · Certified

**Hypotheses.** On a compact price interval strictly inside the weak derivative interval, use a sigma-finite time measure and the limiting centred conditional-fibre field. Require the distributional identity ∂ₓM=M(centred mean+price mean), centring, a strictly positive finite lower bound of the marginal density and fibre marginal mass ≤1. Require finite joint centred and price energies and an essentially uniform marginally weighted inverse moment budget of order β>1.

**Conclusion.** The reciprocal square root of M has the mixed Sobolev regularity at exponent p=2β/(1+β), with absolutely continuous sections and the common limiting moment.

**Formal proof.** Apply sectional centring and Hölder to control the reciprocal derivative. Pass to mixed sectional bounds using one selected limit with the same marginal lower bound, and reconstruct measurable absolutely continuous sections.

**Scope.** The positive-time application uses bounds on each compact slab separately. The statement gives no uniform bound through time zero.

Lean declaration `DufetelleMath.MathematicalFinance.reciprocal_conditional_moment_regularity`
after `import LSV.Calibration.ConditionalSobolev.Regularity`. [Lean source](../LSV/Calibration/ConditionalSobolev/Regularity.lean)

[Related Lean applications](../AI/Domains/MathematicalFinance.md)

### Relative derivative bounds for finite-contrast test weights

`dfm.finance.finite-contrast-polynomial-test-weight` · Level A · Certified

**Hypotheses.** The reference density is nonnegative. Its derivatives of the specified order have a polynomial-Gaussian envelope with bounded centres and precision bounded away from zero. The mixing proportion is positive and at most one.

**Conclusion.** The mixed density is positive and the derivatives of the specified order are uniformly bounded relative to it. The normalized polynomial component has this property at every spatial order.

**Formal proof.** Normalize the quadratic factor at the differentiation point to bound the iterated derivatives of its power. Bound uniformly the Gaussian envelope divided by the polynomial density, and use the positive lower bound supplied by the mixture component.

**Scope.** The localized flux commutators and a noncompact parabolic inverse require further arguments.

Lean declaration `DufetelleMath.MathematicalFinance.finiteContrast_mixedTestDensity_relative_iteratedFDeriv`
after `import DufetelleMath.MathematicalFinance.FiniteContrastPolynomialTestDensity`. [Lean source](../DufetelleMath/MathematicalFinance/FiniteContrastPolynomialTestDensity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Restriction of intrinsic periodic state and coefficient increments

`dfm.pde.periodic-lsv-native-initial-increments` · Level A · Certified

**Hypotheses.** Take two nested initial intervals and the corresponding periodic Sobolev spaces, with spatial order at least four.

**Conclusion.** Restricting the state and five extended data coordinates gives the shorter renormalized state and the original short coefficient paths.

**Formal proof.** Extend each short path by its terminal value with the explicit ratio of the data scales. The ratio cancels upon decoding. Restrict the zero-trace state graph and use its canonical continuous representation.

**Scope.** The result concerns the six increments and their coordinate maps. The solution equation on the shorter graph is a separate step.

Lean declaration `DufetelleMath.MathematicalFinance.periodicContinuousSumIncrements_initialRestriction`
after `import DufetelleMath.MathematicalFinance.PeriodicShortTimeDataExtension`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicShortTimeDataExtension.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Scalar payoff sensitivity from a twofold Duhamel identity

`dfm.numerics.scalar-payoff-duhamel-remainder` · Level A · Certified

**Hypotheses.** The payoff increments admit the two Duhamel identities. Their first-order term is a bounded linear functional and the ordered second integrand has a uniform quadratic bound in the perturbation.

**Conclusion.** The linear functional is the Fréchet derivative. With uniform bound M on the second integrand, the remainder is at most M times T squared divided by two.

**Formal proof.** Subtract the first integral, apply the second identity, and integrate the norm bound on the ordered time triangle. A quadratic remainder gives the little-o criterion.

**Scope.** The Duhamel identities and the scalar propagator estimates are hypotheses of this theorem.

Lean declaration `DufetelleMath.MathematicalFinance.hasFDerivAt_pricePayoff_of_duhamel`
after `import DufetelleMath.MathematicalFinance.ScalarRiskOrderedRemainder`. [Lean source](../DufetelleMath/MathematicalFinance/ScalarRiskOrderedRemainder.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Scalar price projection of the nonlinear periodic recalibration equation

`dfm.pde.periodic-lsv-nonlinear-marginal-equation` · Level A · Certified

**Hypotheses.** Let the reference and perturbed local variances be constant along factor fibres. Assume the units and half-ball condition for the physical quotient and a zero of the centered residual.

**Conclusion.** The lifted marginal of the time derivative is the scalar price operator applied to the difference between the perturbed and reference price fluxes.

**Formal proof.** In the product flux, pull the local variance and marginal terms outside the factor average. The average of the remaining factor is the denominator of the recalibration quotient. Project the four spatial operators on the Bochner space.

**Scope.** The equation is centered at the reference and uses the lifted marginal on the unit torus.

Lean declaration `DufetelleMath.MathematicalFinance.periodicRecalibration_project`
after `import DufetelleMath.MathematicalFinance.PeriodicNonlinearMarginal`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicNonlinearMarginal.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Shifted likelihood mixture under a positive spot deformation

`dfm.finance.mixed-market-shifted-density` · Level A · Certified

**Hypotheses.** Use a bijective differentiable real deformation with positive Jacobian, a measurable factor mixture with the stated joint integrability, and an arbitrary terminal test.

**Conclusion.** The pushed-forward mixture has the stated inverse-coordinate formula in all test integrals, with the likelihood evaluated at the shifted inverse coordinate and the deterministic Jacobian in the denominator.

**Formal proof.** Change variables for each fixed factor coordinate and displacement, then use Fubini. Companion theorems construct disjoint smooth strike profiles away from the ATM coordinate and bound profile evaluations by the L¹ derivative.

**Scope.** The stochastic conditional laws and the differentiability of the actual weighted likelihood fields are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.integral_smile_shifted_mixture_density`
after `import DufetelleMath.MathematicalFinance.MixedStrikeDensity`. [Lean source](../DufetelleMath/MathematicalFinance/MixedStrikeDensity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Short-maturity CIR damping at high Fourier frequencies

`dfm.finance.cir-short-maturity-fourier-damping` · Level A · Certified

**Hypotheses.** The independent noise variance is positive, and the scaled frequency dominates mean reversion and the inverse half-life threshold.

**Conclusion.** The CIR Riccati coefficient of the integrated variance is at least the published linear function of absolute Fourier frequency.

**Formal proof.** Bound the numerator at one half-life and compare the denominator with twice the characteristic rate.

**Scope.** The result bounds the coefficient in the affine transform. Application to a random law uses that transform representation.

Lean declaration `DufetelleMath.MathematicalFinance.cirIntegratedRiccati_fourier_lower`
after `import DufetelleMath.MathematicalFinance.CIRHighFrequencyBound`. [Lean source](../DufetelleMath/MathematicalFinance/CIRHighFrequencyBound.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Short-time analytic periodic recalibration from a smooth initial density

`dfm.pde.periodic-lsv-analytic-initial-primitive-branch` · Level A · Certified

**Hypotheses.** Use smooth unit-periodic physical fields with jointly continuous high spatial jets, strictly positive initial density, and a uniform strict correlation bound.

**Conclusion.** One positive initial horizon works for the reduced coefficient radius. The restricted solution perturbation is analytic and its unforced Bochner primitive has the prescribed initial value.

**Formal proof.** Freeze the initial density while keeping the five coefficient fields. Obtain the physical state inverse and continuous reference source, use the fixed-forcing contraction, and cancel the centering term on the initial cutoff interval.

**Scope.** The spatial source in the primitive is the restriction of the auxiliary source. Identification with classical or entropy solutions and the path law is a separate step.

Lean declaration `DufetelleMath.MathematicalFinance.exists_analytic_periodicRecalibration_fromInitial`
after `import DufetelleMath.MathematicalFinance.PeriodicStationaryRecalibration`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicStationaryRecalibration.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Short-time unforced primitive from a stationary periodic reference

`dfm.pde.periodic-lsv-stationary-cutoff-unforced-primitive` · Level A · Certified

**Hypotheses.** The physical reference density is stationary. A continuous representative of its spatial source is cut to an initial interval, and the centered residual reaches that cutoff source.

**Conclusion.** The restricted perturbed density satisfies the unforced primitive equation on the initial interval with the reference initial value.

**Formal proof.** Use the stationarity of the continuous representative and the time graph compatibility to identify the reference Bochner value. The cutoff cancels the centering term on the shorter interval, and the perturbed value has zero initial increment there.

**Scope.** The source on the shorter interval is the restriction of the auxiliary spatial source.

Lean declaration `DufetelleMath.MathematicalFinance.periodicStationaryRecalibration_unforced_initialPrimitive`
after `import DufetelleMath.MathematicalFinance.PeriodicUnforcedReference`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicUnforcedReference.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Smooth conditional transports on a physical variance-clock height line

`dfm.finance.physical-variance-clock-smooth-fixing-line` · Level A · Certified

**Hypotheses.** Two actual basis Itô integrals and their cell integrals have the stated certificates. The independent clock density is nonnegative with positive accumulated clock in every cell. A positive affine height segment drives the physical Lamperti paths.

**Conclusion.** The physical fixation vectors on the segment have one measurable background and one independent standard Gaussian reserve vector. Their terminal maps are jointly C³ along the control line and each reserve, with positive Jacobian.

**Formal proof.** Linearity of the two basis noises preserves the reserve decomposition. The positive band permits a smooth extension near the ends. Restrict the global equation to the fixing cells and identify the terminal maps by pathwise uniqueness.

**Scope.** The representation uses supplied finite-energy Itô certificates. The uniform moment bounds for the pulled physical scores and the recalibrated adjoint require the remaining stochastic estimates.

Lean declaration `DufetelleMath.MathematicalFinance.exists_actual_varianceClock_smooth_fixing_line`
after `import DufetelleMath.MathematicalFinance.ActualVarianceClockFixingLine`. [Lean source](../DufetelleMath/MathematicalFinance/ActualVarianceClockFixingLine.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Smooth path price derivative on the common variance-clock driver

`dfm.finance.variance-clock-smooth-path-price-derivative` · Level A · Certified

**Hypotheses.** Use the dissipative Lamperti family on one autonomous factor and Brownian driver. The factor has bounded fixed-time second and fourth moments. The bounded payoff has a continuous bounded response and a uniform quadratic remainder.

**Conclusion.** The height price has a Fréchet differential given by the expected payoff response to the linearized path. The differential is bounded in the calendar L² norm, with quadratic remainder in uniform norm.

**Formal proof.** Apply the total-occupation bound to the pathwise residual and pass it through the smooth payoff. Use the path coupling to control the first and fourth moments of the path increment.

**Scope.** The payoff acts on Lamperti paths. Its uniform derivative and remainder bounds are hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.exists_varianceClock_smooth_path_price_hasFDerivAt`
after `import DufetelleMath.MathematicalFinance.VarianceClockSmoothPathPrice`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockSmoothPathPrice.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Smooth physical grid-price adjoint of weighted realized variance

`dfm.finance.variance-clock-physical-grid-price-l2-adjoint` · Level A · Certified

**Hypotheses.** Use the positive spatial leverage and weight with the given derivative bounds, dissipativity, autonomous factor budgets and essentially bounded initial log spot. The bounded grid payoff has a bounded continuous differential and a uniform quadratic remainder.

**Conclusion.** The actual physical log-spot family realizes the weighted target curve. The finite-grid price has the unique backward L² sensitivity in the target direction, with a quadratic local remainder in uniform norm.

**Formal proof.** Transport the grid through the inverse Lamperti map. Apply the common-driver payoff variation and the backward adjoint to the same calibrated family, then identify the physical Itô equation.

**Scope.** The payoff coordinates are physical log-spot fixings. The initial log spot is essentially bounded.

Lean declaration `DufetelleMath.MathematicalFinance.exists_weightedRealizedVariance_calibrated_grid_price_L2_adjoint`
after `import DufetelleMath.MathematicalFinance.VarianceClockPhysicalGridPriceAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockPhysicalGridPriceAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Spatial adjoint of the periodic calibrated tangent

`dfm.pde.periodic-lsv-spatial-tangent-adjoint` · Level A · Certified

**Hypotheses.** Use smooth periodic state and test functions on the physical price and factor rectangle.

**Conclusion.** Pairing the physical tangent divergence against a test equals pairing the state against the local backward generator with its exact fibre correction.

**Formal proof.** Integrate the price and factor currents by parts, then transpose each rank-one fibre term by exchanging the two scalar fibre integrals.

**Scope.** The equality is on smooth spatial tests. The Bochner adjoint regularity is a separate step.

Lean declaration `DufetelleMath.MathematicalFinance.tangent_divergence_pairing_eq_spatialAdjoint`
after `import DufetelleMath.MathematicalFinance.PeriodicTangentSpatialAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicTangentSpatialAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Stochastic superposition of a positive classical periodic comparator

`dfm.calibration.periodic-comparator-superposition` · Level A · Certified

**Hypotheses.** Take a positive classical calibrated comparator with the coefficient, regularity, periodicity and ellipticity conditions of the signature.

**Conclusion.** There is a canonical torus path law with the given one-time comparator laws and the stated torus stochastic equation.

**Formal proof.** Build the diffusion from the forward curves, reconstruct the drivers and prove the conditional-moment identity on the common occupation.

**Scope.** The theorem constructs a comparator law from its regular density. Strong realization is a separate theorem.

Lean declaration `LSV.ClassicalCalibratedPeriodicSolution.exists_comparator_torus_equation`
after `import LSV.StrongExistence.PeriodicClassicalWeakLaw`. [Lean source](../LSV/StrongExistence/PeriodicClassicalWeakLaw.lean)

[Related Lean applications](../AI/Domains/MathematicalFinance.md)

### Strong realization of a specified calibrated weak log-price law

`dfm.calibration.strong-realization` · Level A · Certified

**Hypotheses.** Start from a weak log-price/factor solution on any probability base, with continuous adapted state paths inside an open factor domain and its correlated Brownian Itô equations. Its moment M has exact calibration and inverse-square-root mixed Sobolev bounds for p>1 on compact positive-time slabs. Require the signature’s scalar local-variance smoothness, bounded price derivatives, correlation bound and local price regularity of √v and correlation, and the specified local factor comparison.

**Conclusion.** The calibrated weak law is realized strongly on the prescribed Brownian base with the same initial joint law and fixed M. Pathwise uniqueness holds in the class with the prescribed log-price marginal curve.

**Formal proof.** Apply exponential Itô under trajectorywise finite energy, infer the scalar weak forward equation by calibration, rotate the drivers and put state and Brownian paths on one space. Couple conditionally, stop common compact regions, contract with the prescribed densities and use diagonalization to obtain the adapted map.

**Scope.** This is a fixed-law realization and a fixed-moment uniqueness class. It does not compare the nonlinear moments attached to arbitrary competitors.

Lean declaration `DufetelleMath.MathematicalFinance.calibrated_strong_log_realization`
after `import LSV.StrongExistence.CalibratedLogRealization`. [Lean source](../LSV/StrongExistence/CalibratedLogRealization.lean)

[Related Lean applications](../AI/Domains/MathematicalFinance.md)

### Strong realization of the selected calibrated law for an autonomous factor

`dfm.calibration.interval-strong-existence` · Level A · Certified

**Hypotheses.** In addition to the open-interval weak hypotheses, the factor drift, factor diffusion and correlation depend only on time and factor. The factor equation has pathwise uniqueness in the interval for the two prescribed noises. Variance may depend on price.

**Conclusion.** One selected calibrated path law has a Borel solution map for all prescribed inputs of the given law and a two-dimensional Brownian motion. The solution is adapted after completion and retains the exact conditional moment, every marginal, the true price martingale and both Sobolev estimates.

**Formal proof.** Use the logarithmic estimate and a maximal function to compare prices with a common factor. Couple two samples conditionally on the initial state and drivers. Diagonality yields the map, then the integral equations transfer to each input space.

**Scope.** Comparison holds at the selected law. Uniqueness among nonlinear laws remains open in this generality.

Lean declaration `LSV.Interval.calibrated_strong_existence`
after `import LSV.Autonomous.GeneralTheorem`. [Lean source](../LSV/Autonomous/GeneralTheorem.lean)

[Related Lean applications](../docs/EXISTENCE_FORTE.md)

### Strong realization shared by admissible price multipliers

`dfm.calibration.simultaneous-strong-rescaling` · Level A · Certified

**Hypotheses.** The base model meets the interval assumptions. The factor coefficients are autonomous and the factor equation has pathwise uniqueness.

**Conclusion.** A single selected law has a strong realization and admits restoration of every positive Borel multiplier with the required sectionwise integrability on its price law.

**Formal proof.** Retain the order-h occupation moment in weak selection, construct the strong map for that law and restore the physical moment on every realization.

**Scope.** The multiplier may be discontinuous. Logarithmic regularity is for the base denominator. Uniqueness is only used at a fixed law.

Lean declaration `LSV.Calibration.V5.calibrated_strong_rescaling`
after `import LSV.Calibration.V5.Existence`. [Lean source](../LSV/Calibration/V5/Existence.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Taylor remainder for bounded Borel prices on a nonlinear Gaussian fixing grid

`dfm.finance.gaussian-fixing-grid-borel-price-taylor` · Level A · Certified

**Hypotheses.** The fixing law comes from monotone Gaussian cell transports with measurable background and independent reserves. The cell score identities, absolute continuity and integrated second variation budget hold along the normalized parameter segment.

**Conclusion.** The price difference minus the integral against the first total score is bounded by half the second density variation budget times the payoff bound.

**Formal proof.** Differentiate the product of transition densities at a fixed history. Use the conditional product law with the background and integrate its quadratic Taylor remainder against the payoff.

**Scope.** The stated score identities and moment budgets are inputs for the family of terminal transports.

Lean declaration `DufetelleMath.MathematicalFinance.abs_gaussian_grid_borel_price_taylor_remainder_le`
after `import DufetelleMath.MathematicalFinance.GaussianGridBorelPrice`. [Lean source](../DufetelleMath/MathematicalFinance/GaussianGridBorelPrice.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Taylor remainder for bounded Borel prices under a Gaussian terminal transport

`dfm.finance.gaussian-transport-borel-price-taylor` · Level A · Certified

**Hypotheses.** Each terminal map is a differentiable order isomorphism with positive derivative. The density and its first variation are absolutely continuous along the parameter segment, with the stated integrated score budgets.

**Conclusion.** The price difference minus the first density variation against the payoff is bounded by half the uniform second variation budget times the payoff bound.

**Formal proof.** Change variables in the Gaussian price, integrate the second density variation along the segment and use Fubini and the payoff bound.

**Scope.** The theorem treats a scalar terminal transport and assumes the variation budgets.

Lean declaration `DufetelleMath.MathematicalFinance.abs_gaussianTransport_borel_payoff_taylor_remainder_le`
after `import DufetelleMath.MathematicalFinance.GaussianTransportBorelRemainder`. [Lean source](../DufetelleMath/MathematicalFinance/GaussianTransportBorelRemainder.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Terminal smile transport score bounds with one inverse reserve moment

`dfm.finance.terminal-smile-single-inverse-moment-scores` · Level A · Certified

**Hypotheses.** The nonnegative score envelope has uniformly bounded conditional second moment before the active window. The inverse variance and its product with the standardized Gaussian square have bounded first moments. The two scores satisfy their pointwise envelope inequalities.

**Conclusion.** The first score has bounded second moment and the mixed second score has bounded first absolute moment, with the explicit constants of the fixing estimate.

**Formal proof.** Use the restricted square-root bound and extend domination on each past event to all nonnegative past-measurable weights. The Gaussian square consumes one inverse variance moment when the two variables are independent.

**Scope.** The theorem applies to scores satisfying the envelope and conditioning hypotheses. Differentiability in total variation of the physical law requires construction of the active-window flow and its variations.

Lean declaration `DufetelleMath.MathematicalFinance.terminalSmile_transport_scores_one_inverse_moment`
after `import DufetelleMath.MathematicalFinance.TerminalSmileOccupationScores`. [Lean source](../DufetelleMath/MathematicalFinance/TerminalSmileOccupationScores.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Terminal strike adjoint separates a digital from finite put quotes

`dfm.finance.terminal-adjoint-separates-digital-from-puts` · Level A · Certified

**Hypotheses.** The log-strike of the digital differs from the ATM center. The two density profiles have two continuous derivatives, and the marked density at the digital strike is positive.

**Conclusion.** A compact smooth direction vanishes at all quoted strikes and at the ATM center. The terminal adjoint on all specified puts is zero while its digital value is the negative of the marked density at the digital strike.

**Formal proof.** Integrate by parts for the digital and for each put. The digital uses the slope and value of the density-weighted direction, while the put uses its value only. A compact bump multiplied by distance from the digital strike realizes the required unit slope.

**Scope.** The calculation concerns the terminal-window limit. Identification with the actual derivative of a stochastic payoff at finite window width requires the uniform marked remainder estimate.

Lean declaration `DufetelleMath.MathematicalFinance.exists_terminal_direction_separates_digital_from_puts`
after `import DufetelleMath.MathematicalFinance.TerminalStrikeAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/TerminalStrikeAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### The CIR generator of an isotropic OU squared-radius lift

`dfm.finance.cir-ou-radial-generator` · Level A · Certified

**Hypotheses.** There are finitely many scalar OU coordinates with common mean reversion and volatility, and the stated CIR drift relation holds. The scalar test has two derivatives.

**Conclusion.** On a scalar test composed with the squared radius, the OU generator is exactly the CIR generator with the stated mean reversion and quadratic coefficient.

**Formal proof.** Differentiate the squared radius in each coordinate, apply the chain rule twice, and sum the OU coordinate generators.

**Scope.** This is a generator identity. Pathwise Brownian reconstruction, boundary nonattainment and the recalibrated branch require additional arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirRadialSquare_OU_generator`
after `import DufetelleMath.MathematicalFinance.CIRRadialLift`. [Lean source](../DufetelleMath/MathematicalFinance/CIRRadialLift.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Time locality of the exact periodic recalibration source

`dfm.pde.periodic-lsv-physical-source-initial-restriction` · Level A · Certified

**Hypotheses.** Use the unit reference denominators of the periodic physical model and relative increments in the algebra half ball.

**Conclusion.** Restricting the Bochner source equals building the physical source from the restricted coefficient and state fields.

**Formal proof.** Time restriction is a contractive algebra map. It commutes with the fibre average, inverse units and normalized square roots. The spatial operators are evaluated on the same strong values almost everywhere.

**Scope.** The equality applies before solving the nonlinear equation and uses the stated relative-radius bound.

Lean declaration `DufetelleMath.MathematicalFinance.periodicPhysicalNonlinearSource_initialRestriction`
after `import DufetelleMath.MathematicalFinance.PeriodicTimeAlgebraInitialRestriction`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicTimeAlgebraInitialRestriction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Transfer of curve risk to successive premium increments

`dfm.finance.cumulative-premium-increment-adjoint` · Level A · Certified

**Hypotheses.** The cumulative quote Jacobian is obtained by the prefix sums of the increment Jacobian, and a cumulative adjoint solves the gradient equation.

**Conclusion.** The suffix sums of the cumulative weights solve the corresponding adjoint system for the premium increments.

**Formal proof.** Reverse the order of the finite sums in the cumulative pairing.

**Scope.** The formula concerns absolute increments. Relative risks then multiply by the reference cell premium.

Lean declaration `DufetelleMath.MathematicalFinance.incrementPremiumRisk_solves`
after `import DufetelleMath.MathematicalFinance.CumulativePriceAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/CumulativePriceAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unforced periodic recalibration with the reference initial value

`dfm.pde.periodic-lsv-unforced-initial-value` · Level A · Certified

**Hypotheses.** The reference satisfies the Bochner primitive equation, and the perturbation solves the centered residual with zero initial trace.

**Conclusion.** The perturbed physical density satisfies the unforced Bochner primitive equation with the source at the new data and the same continuous initial trace.

**Formal proof.** Add the zero-trace primitive relation to the reference primitive relation. The residual identity gives the total derivative as the perturbed physical source.

**Scope.** The result is stated in the Sobolev Bochner graph.

Lean declaration `DufetelleMath.MathematicalFinance.periodicRecalibration_unforcedPrimitive`
after `import DufetelleMath.MathematicalFinance.PeriodicUnforcedReference`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicUnforcedReference.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unforced short-time physical primitive and conservation of mass

`dfm.pde.periodic-lsv-local-initial-primitive-mass` · Level A · Certified

**Hypotheses.** Take a stationary reference, a continuous representative of its source, and the matching cutoff in the centered residual. The state and data lie within the admissible radius.

**Conclusion.** The shorter primitive uses the exact shorter-time quotient and the state increment has zero total mass at all shorter times.

**Formal proof.** Cancel the centering term on the initial interval and apply source locality. The zero Fourier mode of the restricted source vanishes and the zero-trace time graph retains this mean.

**Scope.** The result is a strong Sobolev primitive and a continuous-trace identity. Identification with a path law is a separate step.

Lean declaration `DufetelleMath.MathematicalFinance.periodicStationaryRecalibration_unforced_initialPrimitive_physical`
after `import DufetelleMath.MathematicalFinance.PeriodicShortTimeSourceLocality`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicShortTimeSourceLocality.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform Borel price remainder for actual variance-clock fixings

`dfm.finance.actual-variance-clock-fixing-borel-price` · Level A · Certified

**Hypotheses.** The basis and reference Itô integrals are certified, each clock is positive, and the factor occupations and inverse reserve clocks have the stated moments. The total centered additive shocks satisfy the calendar L⁴ bound.

**Conclusion.** A bounded Borel payoff of the factor and the physical fixings has an integrated Gaussian score on each height line. The remainder is uniformly quadratic in the calendar L² direction size.

**Formal proof.** Use the actual cell paths with one normalized reserve vector. Recover the actual centered shock by restoring the reserve loading and derive each terminal jet envelope from its physical cell equation. Integrate the conditional cell density derivatives and transport the result to the actual fixing law.

**Scope.** The model-specific moment and Itô certificates are inputs. The equality of the first variation with a continuous linear form across directions is a separate step for the calibrated adjoint.

Lean declaration `DufetelleMath.MathematicalFinance.abs_actual_varianceClock_fixing_price_taylor`
after `import DufetelleMath.MathematicalFinance.ActualVarianceClockFixingPrice`. [Lean source](../DufetelleMath/MathematicalFinance/ActualVarianceClockFixingPrice.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform Borel price remainder for smooth Gaussian fixing families

`dfm.finance.uniform-gaussian-fixing-borel-price` · Level A · Certified

**Hypotheses.** The conditional Gaussian terminal maps are jointly measurable and C³ on each control line, with positive Jacobians. Pulled cell scores have the stated common moment envelopes and directional sizes.

**Conclusion.** The integrated first score is bounded linearly in the direction size, and the bounded Borel price has a quadratic Taylor remainder with one constant for the family.

**Formal proof.** Product density derivatives identify the pulled grid scores including cross terms. Hölder estimates their integrals from the common envelopes and gives the price remainder on the sampling space.

**Scope.** The certificate begins with the pulled score envelopes. Their uniform verification for the physical variance-clock model and the calibrated Borel adjoint are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.abs_smooth_gaussian_fixing_price_taylor_of_uniform_pulled_scores`
after `import DufetelleMath.MathematicalFinance.SmoothGaussianFixingUniformPrice`. [Lean source](../DufetelleMath/MathematicalFinance/SmoothGaussianFixingUniformPrice.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform Fréchet derivative of the variance-clock occupation curve

`dfm.finance.variance-clock-occupation-frechet-derivative` · Level A · Certified

**Hypotheses.** A bounded local height band gives actual common-driver Itô paths for a nonnegative autonomous factor with bounded fixed-time second and fourth moments. The dissipative profile and the observed weight have the stated Lipschitz, derivative and Taylor bounds.

**Conclusion.** The occupation curve has a bounded Fréchet derivative given by the expectation of the linearized path against the factor and profile derivative. Its uniform remainder is quadratic in the height increment.

**Formal proof.** Use the coupled fourth-moment bound to make the fixed-date occupation Taylor estimates uniform. Almost-sure linearity passes through the expectation, and uniform convergence of continuous difference quotients gives a continuous linear response curve.

**Scope.** This result concerns the occupation map at a fixed height. Further differentiation of the positive root update and the calibrated fixed-point branch uses this map.

Lean declaration `DufetelleMath.MathematicalFinance.exists_varianceClockOccupation_hasFDerivAt`
after `import DufetelleMath.MathematicalFinance.VarianceClockOccupationFrechet`. [Lean source](../DufetelleMath/MathematicalFinance/VarianceClockOccupationFrechet.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform comparison of integer price bands with exponential windows

`dfm.finance.noncompact-price-window-comparison` · Level A · Certified

**Hypotheses.** The price coordinate is measurable and the underlying integrand is nonnegative on a measured space.

**Conclusion.** Uniform integral bounds over bands imply uniform windowed bounds with a finite comparison constant. Each band integral is controlled by its own windowed integral.

**Formal proof.** Use the floor partition, a lower bound on one band, and a summable geometric upper bound on every band after translating the integer index.

**Scope.** This comparison concerns order zero; higher Sobolev comparisons and parabolic estimates require further steps.

Lean declaration `DufetelleMath.MathematicalFinance.noncompactPriceWindowSq_uniform_integral_comparison`
after `import DufetelleMath.MathematicalFinance.NoncompactUniformLocalWindow`. [Lean source](../DufetelleMath/MathematicalFinance/NoncompactUniformLocalWindow.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform inverse moments from affine Laplace comparison

`dfm.finance.negative-power-boundary-inverse-moments` · Level A · Certified

**Hypotheses.** The factor is positive almost surely and obeys the stated affine Laplace upper bound. The starting-point exponential coefficient has a uniform positive lower bound, and the requested moment order is positive and below the shape parameter.

**Conclusion.** All factor variables in the family have a uniformly bounded inverse moment of the requested order.

**Formal proof.** Separate the Laplace parameter at one, dominate the affine tail by a uniform inverse power, and integrate it against the Mellin weight using Tonelli and the Gamma integral.

**Scope.** The affine comparison is an input. The nonlinear market inverse and strong convergence of adjoints in the singular pivot require further steps.

Lean declaration `DufetelleMath.MathematicalFinance.negativePower_inverse_moments_of_affine_laplace`
after `import DufetelleMath.MathematicalFinance.NegativePowerBoundaryMoments`. [Lean source](../DufetelleMath/MathematicalFinance/NegativePowerBoundaryMoments.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform small-cell inverse moments of normalized CIR occupation

`dfm.finance.short-time-integrated-cir-inverse-budget` · Level A · Certified

**Hypotheses.** The positive occupation random variable has Laplace transform bounded by the comparison CIR affine test. The cell length is positive and bounded by the fixed horizon.

**Conclusion.** After dividing the occupation integral by cell length squared, every positive inverse moment has an explicit uniform bound. With a suitable early-exit probability, a companion theorem improves the scale to the physical time average near a positive start.

**Formal proof.** Apply the affine square-root-frequency bound with a frequency divided by cell length squared, which cancels the time dependence in the exponent. Integrate the resulting envelope by the Mellin identity and use Cauchy on the bad event for the stronger scale.

**Scope.** The comparison residual is verified. The conditional stochastic comparison and the needed early-exit probability bounds for actual factors are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.cirIntegratedVariance_scaled_inverse_moment_of_laplace_le`
after `import DufetelleMath.MathematicalFinance.ShortTimeIntegratedCIR`. [Lean source](../DufetelleMath/MathematicalFinance/ShortTimeIntegratedCIR.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform terminal-window limits for the normalized smile response

`dfm.finance.terminal-smile-uniform-window-limit` · Level A · Certified

**Hypotheses.** The variance slices converge in Lᵖ, the conditional Gaussian parameters converge almost everywhere, and the positive variance reserve has the conjugate moment. The normalized first variation has the indicated uniform window estimate, and the finite-shock Taylor error is negligible at the window scale.

**Conclusion.** Both the normalized tangent and the normalized finite price difference converge uniformly over the strike and profile indices to the same variance-weighted terminal density response.

**Formal proof.** Average the variance difference using Jensen and Fubini. Use compact uniform convergence of Gaussian densities, dominated convergence, and Hölder to identify the leading term. The scaled Taylor bound controls the finite-shock error.

**Scope.** The uniform leading-order estimate and the finite-shock Taylor bound are inputs from the stochastic window representation.

Lean declaration `DufetelleMath.MathematicalFinance.tendstoUniformly_terminalSmile_terminal_window_price`
after `import DufetelleMath.MathematicalFinance.TerminalSmileWindowLimit`. [Lean source](../DufetelleMath/MathematicalFinance/TerminalSmileWindowLimit.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform test-weight coercivity for finite-contrast product fibres

`dfm.finance.finite-contrast-product-fibre-coercivity` · Level A · Certified

**Hypotheses.** The variance ratio is bounded above and positively below, the two fibre densities have unit mass, and the vector correlation has norm below one. The horizontal gradient has zero fibre mass.

**Conclusion.** One positive mixture weight suffices for every fibre in the band. The integrated centred energy controls both gradient squares after subtraction of the true horizontal projection defect.

**Formal proof.** Estimate the projection defect in the inverse test-density norm. Use the centred Fisher inequality and the vector correlation bound, then absorb the defect with one common mixture parameter.

**Scope.** The lower-order flux terms, localized strong estimates and inversion on the noncompact parabolic graph are additional steps.

Lean declaration `DufetelleMath.MathematicalFinance.exists_finiteContrast_uniform_test_fibre_coercivity`
after `import DufetelleMath.MathematicalFinance.FiniteContrastFibreEnergy`. [Lean source](../DufetelleMath/MathematicalFinance/FiniteContrastFibreEnergy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unique quote reconstruction certified by the active KKT equations

`dfm.numerics.active-quote-reconstruction` · Level A · Certified

**Hypotheses.** The symmetric quadratic form is positive definite. The candidate satisfies stationarity and the active equalities with nonnegative multipliers.

**Conclusion.** Every different candidate satisfying the active inequalities has strictly higher objective.

**Formal proof.** Expand the quadratic objective around the stationary point. The linear term becomes the nonnegative multiplier pairing with the constraint slacks.

**Scope.** The result certifies a finite-dimensional reconstruction. Conditions on the entire reconstructed price surface must be supplied by its basis or constraints.

Lean declaration `DufetelleMath.MathematicalFinance.activeQuoteKKT_strict_minimum`
after `import DufetelleMath.MathematicalFinance.ActiveQuoteReconstruction`. [Lean source](../DufetelleMath/MathematicalFinance/ActiveQuoteReconstruction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak evolution of Heston fibre moments

`dfm.finance.heston-fibre-weak-hierarchy` · Level A · Certified

**Hypotheses.** A canonical law satisfies the compact-test martingale problem, the Heston coefficient identities and the stated uniform leverage and factor supremum moment bounds.

**Conclusion.** The factor-weighted log-strike marginals satisfy the four terms of the time-integrated weak hierarchy, including degree zero at the boundary.

**Formal proof.** Differentiate the polynomial factor test, remove the spatial stops by dominated convergence, then project each generator term onto its weighted marginal.

**Scope.** The result uses measures on log-strikes and assumes the selected joint law. The calendar jet construction also needs regularity of the densities.

Lean declaration `DufetelleMath.MathematicalFinance.hestonFibrePower_weak_evolution`
after `import DufetelleMath.MathematicalFinance.HestonFibreHierarchy`. [Lean source](../DufetelleMath/MathematicalFinance/HestonFibreHierarchy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Absolute continuity of the first-moment CIR occupation measure

`dfm.calibration.cir-first-density` · Level B · Certified

**Hypotheses.** A Young limit of calibrated truncations under (H) and (R) with nonnegative integrable initial factor and positive CIR parameters.

**Conclusion.** The joint space-time law is absolutely continuous on the price and positive factor cylinder.

**Formal proof.** Use the square root coordinate and compact squared cutoffs. Control the regularized price primitive by the price marginal and strict correlation bound. Apply the local quadratic estimate and remove the countable weights.

**Scope.** The statement concerns occupation in time. Singular initial laws are allowed.

Lean declaration `LSV.Calibration.CIR.FirstMoment.Young.absolute_continuity`
after `import LSV.Calibration.CIR.FirstDensity`. [Lean source](../LSV/Calibration/CIR/FirstDensity.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Absorption of the dyadic flux pairing at fixed rank

`dfm.calibration.cir-lemma-four` · Level B · Certified

**Hypotheses.** Plain entropy, polynomial barrier and dyadic flux approximation (6.3) with p > 2 and s > 1/2 + 1/p.

**Conclusion.** Each positive tolerance gives a single integrable remainder controlling the price pairing at almost every date for every rank and dual parameter.

**Formal proof.** Use a compensated rational cutoff, interpolate two reciprocal bounds, integrate the approximating flux by parts and sum scales before passing to the exact logarithmic mean.

**Scope.** This estimate assumes the dyadic flux bounds.

Lean declaration `LSV.Calibration.CIR.Flux.lemma_four`
after `import LSV.Calibration.CIR.FluxEstimate`. [Lean source](../LSV/Calibration/CIR/FluxEstimate.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Absorption of the weighted CIR price source

`dfm.calibration.cir-weighted-source` · Level B · Certified

**Hypotheses.** Positive parameters, scalar equation with elliptic Lipschitz target, weight y/(1+y), α below the CIR index and conjugate exponents satisfying j(1+1/α) < b.

**Conclusion.** The price source involving M/L is bounded by an arbitrary positive multiple of the Lyapunov cost plus one integrable time function for all finite ranks and dual vectors.

**Formal proof.** Apply the scalar perspective inequality twice, control the radial moment by gamma domination and absorb the resulting sublinear exponent with Young’s inequality.

**Scope.** The source estimate does not by itself establish the differential energy balance.

Lean declaration `LSV.Calibration.CIR.Score.weighted_source`
after `import LSV.Calibration.CIR.WeightedSource`. [Lean source](../LSV/Calibration/CIR/WeightedSource.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Actual CIR layer balances and the homogeneous chain rule

`dfm.calibration.cir-dynamic-equations` · Level B · Certified

**Hypotheses.** A quadratic construction with the weighted quotient in (10.2) integrable, a positive time slab and compactly supported test satisfying the time and space conditions of Lemma 6.

**Conclusion.** The two tested actions in (10.7) sum to zero at every layer, for any smooth function of the logarithmic mass ratio.

**Formal proof.** Remove the joint cutoffs in the tensor generator, disintegrate, integrate by parts in price on the weighted biased moment, and apply Lemma 6 to the resulting absolutely continuous traces.

**Scope.** The test derivative in the flux acts on the entire product. Noncompact tests require a limiting argument.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.chain_seven`
after `import LSV.Calibration.CIR.DynamicEquations`. [Lean source](../LSV/Calibration/CIR/DynamicEquations.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Additional relative denominator under a joint variance perturbation

`dfm.finance.cir-joint-variance-denominator` · Level B · Certified

**Hypotheses.** Positive horizon at most T₀, shape ν above one and positive rate. A perturbation smooth on the positive factor domain with bounded, pointwise time-continuous price derivatives through order s+1. A compatible time-energy jet of the increment with bound B, at either weight.

**Conclusion.** The additional term π[m eᵥ(1+u)] with m=λy/ν lies in the uniform scalar time space. On every band its trace equals the gamma integral at every date for almost every price. The explicit estimate uses B plus max(1,sqrt(T₀)) times the square root of the energy mass at center zero.

**Formal proof.** Extend the finite price jet by zero outside the positive domain. Add the equilibrium jet to the increment and apply the uniform marked moment estimate. Absolute continuity and gamma positivity recover the physical integrand.

**Scope.** The profile condition (P3) retains its own restriction to variance perturbations independent of price. The remaining flux and solution arguments of Corollary 19.2 are separate.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirJointVarianceDenominator`
after `import DufetelleMath.MathematicalFinance.CIRJointVarianceDenominator`. [Lean source](../DufetelleMath/MathematicalFinance/CIRJointVarianceDenominator.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Adjacent-interval compensation of the conditional CIR mass

`dfm.calibration.cir-compensation` · Level B · Certified

**Hypotheses.** Positive shape, probability profile with finite mean, locally absolutely continuous square root relative to the speed power and finite vertical energy.

**Conclusion.** The squared mass error is bounded by twice the radius divided by the squared index times the vertical energy below twice the radius.

**Formal proof.** Construct the weighted primitive on two intervals, select endpoints using divergence of dy/y and apply Cauchy–Schwarz.

**Scope.** There is no assumed boundary value for the relative density.

Lean declaration `LSV.Calibration.CIR.Profile.compensation`
after `import LSV.Calibration.CIR.Compensation`. [Lean source](../LSV/Calibration/CIR/Compensation.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Adjoint of a frozen variational price from analytic scalar increments

`dfm.finance.cir-frozen-marked-adjoint` · Level B · Certified

**Hypotheses.** A fixed light band and a finite schedule of measurable date selections from a common bounded reference with a Gårding inequality. Linear relative fields are controlled by the same jet budget on every interval. The market-to-increments map and initial pivot data are analytic at the market of interest, with the increments within the perturbation margin there. Marks are bounded measurable and the payoff is a bounded linear functional.

**Conclusion.** The five explicit physical coefficient fields determine interval actions with terminal operators on a common market neighborhood. The marked variational price has an analytic expansion, a derivative computed by the backward adjoint and a local quadratic remainder.

**Formal proof.** Construct the actions on the time energy spaces, compose with the analytic increments and retain half the Gårding margin at the given market. Apply the finite marked adjoint to this family and the signed Borel multipliers.

**Scope.** The two reference bands are available. Linking the analytic increments to each forward solution, identifying the probabilistic price and proving the prescribed complex-radius estimate require further results.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirBandMarkedAdjoint`
after `import DufetelleMath.MathematicalFinance.CIRBandMarkedAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/CIRBandMarkedAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Adjoint of the closed light CIR form against physical tests

`dfm.finance.cir-light-generator-adjoint` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, light localization band. A is C¹, C is continuous and F is smooth. The coefficient profile matches A, C and the logarithmic derivative of the reference ratio F. The test is smooth with compact support on the full plane and its lift represents F times the test. D represents the reaction times the lifted test.

**Conclusion.** For every state in the closed energy graph the local form on the lifted test equals minus the pairing with the physical generator multiplied by F, plus the pivot pairing with D.

**Formal proof.** Apply price and factor integration by parts on the closed graph, collect the mixed and diagonal derivatives and cancel the localization score against the derivative of F.

**Scope.** This identity concerns the spatial form. No evolution in time is assumed.

Lean declaration `DufetelleMath.MathematicalFinance.cirLocalSpatialForm_generator`
after `import DufetelleMath.MathematicalFinance.CIRLocalSpatialGenerator`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLocalSpatialGenerator.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Affine CIR transform of the selected calibrated path law

`dfm.calibration.cir-factor-transition` · Level B · Certified

**Hypotheses.** A calibrated weak solution from a complete test core and a positive time in the horizon.

**Conclusion.** The second projection has the affine CIR transform with the given initial factor law. Its second moment is uniformly bounded in time if the initial second moment is finite.

**Formal proof.** Test the joint equation with spatially truncated exponentials. Differentiate the expected backward exponential along the diagonal using the continuous path law. Bound the second finite difference of the transform and apply Fatou.

**Scope.** The transform is identified separately at each date. The result does not assert uniqueness of the joint process.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.WeakSolution.factor_transition`
after `import LSV.Calibration.CIR.FactorTransform`. [Lean source](../LSV/Calibration/CIR/FactorTransform.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Affine horizontal transport bound in the closed physical CIR graph

`dfm.finance.cir-closed-affine-transport-bound` · Level B · Certified

**Hypotheses.** The gamma shape exceeds one and the rate is positive. The affine current has bounded price coefficients and first price derivatives.

**Conclusion.** The diagonal price pairing with the physical affine current is bounded by explicit mass and first-factor-moment costs at both weights.

**Formal proof.** Integrate by parts on each price slice using the bounded band-weight score. Pass to the closed graph via the Hardy multipliers and the bounded current.

**Scope.** The estimate pays for the affine transport term. The full Gårding bound combines it with the remaining score and rank-one contributions.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirLocalizedAffineTransport_bound`
after `import DufetelleMath.MathematicalFinance.CIRClosedTransportEnergy`. [Lean source](../DufetelleMath/MathematicalFinance/CIRClosedTransportEnergy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Agreement of the light and heavy local CIR forms on divided tests

`dfm.finance.cir-heavy-light-local-form-transfer` · Level B · Certified

**Hypotheses.** The stationary CIR gamma shape exceeds one. The heavy state is in the closed graph, the two coefficient representatives agree in the light measure, and the heavy form uses the heavy factor score.

**Conclusion.** The heavy local form evaluated on a divided compact test equals the light local form on the restricted heavy state and the original test.

**Formal proof.** The density and derivatives restrict with the energy measure. Identify the physical current representatives and apply the cancellation of the heavy factor score in the divided test.

**Scope.** The result concerns the local form on compact interior tests.

Lean declaration `DufetelleMath.MathematicalFinance.cirLocalSpatialForm_heavy_light_pairing`
after `import DufetelleMath.MathematicalFinance.CIRHeavyLightLocalForm`. [Lean source](../DufetelleMath/MathematicalFinance/CIRHeavyLightLocalForm.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### An explicit Feller budget for perturbed CIR factors

`dfm.finance.perturbed-cir-feller-budget` · Level B · Certified

**Hypotheses.** The mean reversion is positive and the reference CIR coefficients have a strict Feller margin.

**Conclusion.** An explicit coefficient neighborhood preserves at least half of that margin and provides the drift minorant, diffusion-square majorant and two-sided variance bounds used by the inverse-power test.

**Formal proof.** Bound the quadratic change of the multiplicative diffusion by a linear expression in the common radius and compare each bounded perturbation with both endpoints of its allowed interval.

**Scope.** The physical branch requires a stopped martingale identity and separate upper exit and analytic estimates.

Lean declaration `DufetelleMath.MathematicalFinance.exists_perturbedCIR_feller_budget`
after `import DufetelleMath.MathematicalFinance.PerturbedCIRBoundary`. [Lean source](../DufetelleMath/MathematicalFinance/PerturbedCIRBoundary.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### An integral criterion for concentration of the CIR Young limit

`dfm.calibration.cir-young-criterion` · Level B · Certified

**Hypotheses.** A calibrated Young limit as in (38) with integrable initial factor.

**Conclusion.** The limit kernel is a point mass almost everywhere if and only if the product of the centered ordinary and biased coordinates converges weakly to zero for each smooth compact test against every integrable price occupation weight.

**Formal proof.** Approximate base weights in L¹. Regularize the biased quotient by adding a constant to the mean and estimate its error. Identify the limit of each cross term and test by the covariance. Use the countable rigidity theorem.

**Scope.** The equivalence does not prove that the price equation forces the centered products to vanish.

Lean declaration `LSV.Calibration.CIR.FirstMoment.Young.criterion`
after `import LSV.Calibration.CIR.YoungCriterion`. [Lean source](../LSV/Calibration/CIR/YoungCriterion.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Analytic CIR calibration and marked prices on the compensated horizon

`dfm.finance.cir-compensated-calibrated-diffusions` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one, positive variance below the order-independent minimum of the local cap and the correlation cap, finite jet index n ≥ 2.

**Conclusion.** One state radius and one market radius work on every admissible initial interval. The analytic solution is locally unique in the energy fixed point formulation. The same state yields a positive weak diffusion with exact variance projection. For all finite grids the expected signed products have a continuous adjoint and a quadratic remainder on the local half-ball.

**Formal proof.** Pin the analytic state to every fixed point in the uniqueness ball. Retain the identification through marked propagation, continuous realization, the physical marginal identity and the correlated SDE reconstruction. Propagate the price differential backwards and bound the remainder on uniform complex directional discs.

**Scope.** The full horizon is allowed. Frozen uniqueness in law concerns positive weak solutions. The analytic price bounds are existential.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_calibratedDiffusions`
after `import DufetelleMath.MathematicalFinance.CIRDiffusionBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRDiffusionBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic CIR mixed flux profiles and their quadratic remainder

`dfm.finance.cir-mixed-relative-flux-remainder` · Level B · Certified

**Hypotheses.** The scalar coefficients form a real commutative Banach algebra. The scalar lift and the action of multipliers on the state are bounded.

**Conclusion.** The two normalized relative profiles have an exact first variation, a local quadratic error bound, and a two-point Lipschitz bound proportional to the radius.

**Formal proof.** The inverse and square-root scalar factors are analytic. Composing with the mixed bilinear action and the linear lift gives the stated derivative and a locally Lipschitz derivative.

**Scope.** The Banach algebra and the bounded mixed action are supplied as hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.BanachLSV.cirMixedRelativeFluxProfiles_remainder_bounds`
after `import DufetelleMath.MathematicalFinance.CIRMixedRelativeFluxProfiles`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMixedRelativeFluxProfiles.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic Dupire conversion on compact price windows

`dfm.numerics.dupire-compact-surface-differential` · Level B · Certified

**Hypotheses.** Compact observation window, bounded linear maturity and curvature observations, and pointwise nonzero strike and reference curvature.

**Conclusion.** The complete variance surface is analytic in the surface norm. At positive strikes and curvature its Fréchet derivative evaluates to the pointwise Dupire differential.

**Formal proof.** The denominator is a unit in the Banach algebra of continuous functions on the compact window. Compose analytic inversion and multiplication, then evaluate the differential along each affine perturbation.

**Scope.** The maturity and curvature maps are assumed to be continuous for the chosen input norm.

Lean declaration `DufetelleMath.MathematicalFinance.analyticAt_compactDupireSurface`
after `import DufetelleMath.MathematicalFinance.CompactDupireSurface`. [Lean source](../DufetelleMath/MathematicalFinance/CompactDupireSurface.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic action of the physical factor current on every selected interval

`dfm.finance.cir-analytic-vertical-action` · Level B · Certified

**Hypotheses.** Light graph with gamma shape above one and positive rate. A measurable selection of dates and an analytic factor perturbation in the space controlling its Euler derivative.

**Conclusion.** One analytic local action has the three physical vertical coefficients at every selected date. The spatial bound is twice the vertical Hardy constant times the norm of the transformed factor direction at the market. It is independent of the schedule.

**Formal proof.** Read the three classes as bounded linear functions of the transformed direction. Compose their time action with the analytic factor square and use the negative-part identity on the closed graph.

**Scope.** A realization of the vertical contribution to the propagator. It needs to be added to the reference and the two other corrections.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirAnalyticVerticalAction`
after `import DufetelleMath.MathematicalFinance.CIRAnalyticVerticalAction`. [Lean source](../DufetelleMath/MathematicalFinance/CIRAnalyticVerticalAction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic bounded Borel coupon prices on weighted traces

`dfm.finance.weighted-borel-marked-price` · Level B · Certified

**Hypotheses.** The inverse trace weight is square integrable. The bounded measurable coupon marks are fixed. The initial trace is analytic and the analytic forward propagators pair with the given Markov kernels against bounded measurable tests.

**Conclusion.** The actual expectation of the product of observed coupons is analytic in the market data.

**Formal proof.** Bound measurable multipliers on the weighted L² trace, pair terminal mass with the inverse weight, and identify the propagated state with the Markov recursion.

**Scope.** A specified calibrated diffusion must supply the weighted weak propagators and their pairing with its transition kernels.

Lean declaration `DufetelleMath.MathematicalFinance.analyticOnNhd_weighted_borelPathExpectation`
after `import DufetelleMath.MathematicalFinance.WeightedBorelMarkedPrice`. [Lean source](../DufetelleMath/MathematicalFinance/WeightedBorelMarkedPrice.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic continuation of the augmented CIR equations with a marked denominator

`dfm.finance.cir-perturbed-quadratic-system` · Level B · Certified

**Hypotheses.** The state and scalar algebra are complete. The real normed parameter space need not be complete. The original quadratic radius conditions and center bound hold. The marked denominator and source corrections are analytic at each state over the zero parameter and vanish there.

**Conclusion.** The state and two scalar increments solve the perturbed system analytically near zero and are locally unique together. The original small solution is recovered at zero. The equations retain (1+z)(1+kx+m)=(1+h)(1+px) and (1+w)²=1+z.

**Formal proof.** Use the exact preconditioned equation with the market slot shifted by −(1+z)m. On the zero parameter slice the known quadratic solution gives an interior point and a partial derivative within one half of the identity. Contraction in the state and formal analytic inversion yield a local branch.

**Scope.** This is an abstract continuation result. The physical branch, positivity and pricing statements require further identifications.

Lean declaration `DufetelleMath.MathematicalFinance.BanachLSV.exists_analytic_cirPerturbedSystem`
after `import DufetelleMath.MathematicalFinance.CIRQuadraticPerturbationBranch`. [Lean source](../DufetelleMath/MathematicalFinance/CIRQuadraticPerturbationBranch.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic correction to the normalized price and covariance sources

`dfm.finance.cir-joint-coefficient-correction` · Level B · Certified

**Hypotheses.** Shape ν above one, positive rate and horizon, locally finite physical measures and order n at least two. The reference price score and covariance coefficient have bounded price jets through n+1 and n+2 respectively.

**Conclusion.** For every scalar pair and state the correction is jointly analytic at zero coefficient perturbation. It vanishes there. Its two physical terms use the reference covariance and the unit-correlation covariance. Both retain the underlying pure and product observations at both weights.

**Formal proof.** Use the principal source operators for the terms differentiated on the joint multiplier. Add the terms differentiated on the reference source, then substitute the two analytic increments of the covariance profile.

**Scope.** The scalar inputs and the state are free arguments. The quotient and fixed point must be connected to these sources.

Lean declaration `DufetelleMath.MathematicalFinance.cirPairedEnergyJet_jointCoefficientCorrection`
after `import DufetelleMath.MathematicalFinance.CIRJointCoefficientCorrection`. [Lean source](../DufetelleMath/MathematicalFinance/CIRJointCoefficientCorrection.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic covariance increments at arbitrary reference correlation

`dfm.finance.cir-joint-covariance-profile` · Level B · Certified

**Hypotheses.** A factor direction and two joint directions for variance and correlation on a fixed time interval, at any retained order s, near the origin in their native norms.

**Conclusion.** There are analytic increments d and b vanishing at zero such that ρ d + b equals (ρ + eρ)(1 + eₛ)√(1 + eᵥ) − ρ for all real ρ at all times and states. The formula includes ρ = 0.

**Formal proof.** Extend the jet product to the completion and invert the quadratic increment there. Multiplicative observations select the positive root. Uniform limits of derivatives and interior smoothness recover the actual jet space. Formal inversion establishes analyticity in the original norm. The factor embedding and the joint product give the two increments.

**Scope.** This identifies the coefficient of the scalar square root. The full perturbed branch and pricing conclusions require further arguments.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirJointCovarianceProfile`
after `import DufetelleMath.MathematicalFinance.CIRJointCovarianceProfile`. [Lean source](../DufetelleMath/MathematicalFinance/CIRJointCovarianceProfile.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic finite marked payoff on the stationary CIR pivot

`dfm.finance.cir-finite-marked-pivot-payoff` · Level B · Certified

**Hypotheses.** Fixed stationary CIR pivot and finite interval durations, analytic dependence of the bounded forms, an invertible zero-trace evolution and Gårding bound at the reference on each interval, bounded fixed marking operators and payoff, and an analytic initial field.

**Conclusion.** The finite composition of weak stationary CIR terminal propagators and marks has an analytic payoff at the reference and a local quadratic price Taylor remainder.

**Formal proof.** Obtain each nearby interval inverse and terminal trace by dense-pivot perturbation. Induct on the marking list with bounded bilinear evaluation and apply the local analytic difference estimate.

**Scope.** The result is for weak stationary-pivot propagation. Stochastic identification of the marked laws is a separate hypothesis.

Lean declaration `DufetelleMath.MathematicalFinance.exists_analytic_cirMarkedPivotPayoff`
after `import DufetelleMath.MathematicalFinance.CIRMarkedPivotPayoff`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMarkedPivotPayoff.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic fixed point for the normalized CIR source at the compensated Gaussian reference

`dfm.finance.cir-compensated-source-branch` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate and volatility parameter ξ, b > 1, positive finite horizon, a positive reference variance below the compensated inverse cutoff, and physical order n ≥ 2 with s = n + 1.

**Conclusion.** With zero center forcing, the normalized physical source equation has an analytic branch in the scalar market algebra. The state is unique in a closed paired energy ball, with common positive state and market radii on every positive initial interval of the full horizon. Both relative multiplier profiles agree with the positive quotient and its positive square root.

**Formal proof.** Use the physical inverse, linear moment maps and paired source operators. Adjoin the two scalar increments, clear the denominator and eliminate the triangular linear terms. Bound the resulting bilinear map by common operator budgets. Analytic contraction gives a branch, and unique reconstruction of scalar increments at fixed state gives uniqueness for the state alone.

**Scope.** The result is a fixed point in the normalized source spaces. The distributional cancellation of the compensated center, positivity of the full density and identification of a calibrated probability law are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_physicalSourceBranch`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalSourceBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalSourceBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic marked adjoint for simultaneous price, covariance and factor perturbations

`dfm.finance.cir-physical-perturbed-adjoint` · Level B · Certified

**Hypotheses.** Gamma shape above one, positive rate, a frozen light reference with positive margin and a measurable clock. The score, covariance and spatial covariance derivative are bounded measurable. The observed relative scalar profiles are analytic and within the scalar tolerance near zero. Coefficient perturbations are read by a continuous linear map.

**Conclusion.** The relative and additive covariance increments are obtained analytically from the physical perturbations without division by correlation. On one neighborhood every finite signed Borel marking schedule admits the marked adjoint for the full form with unique spatial representatives as forms. Nonnegative schedules preserve positivity.

**Formal proof.** Use the same reference score for the scalar variation and both joint time forms, and include the vertical correction on the same clock. Uniform smallness preserves the local margin. Combine the analytic actions, identify all time forms by their coefficients and substitute the physical covariance profiles.

**Scope.** Variational pricing for the observed scalar branch. Stochastic pricing requires identification of the propagator with a physical law on paths.

Lean declaration `DufetelleMath.MathematicalFinance.cirPhysicalPerturbedAdjoint`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalPerturbedAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalPerturbedAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic marked gamma moment on the physical two-weight state

`dfm.finance.cir-paired-marked-moment` · Level B · Certified

**Hypotheses.** Shape ν above one, positive rate, 0 < T ≤ T₀ and both families of locally finite energy measures. The state has paired order n. The mark is smooth on the positive half-plane with bounded horizontal derivatives through n+2 and pointwise time continuity of these jets.

**Conclusion.** In the scalar time jet of order s = n+1 the marked total moment equals L e + B e u with continuous linear L and continuous bilinear B. On each price band the gamma integral holds at every date for almost every price. With M = cirMarkedMomentBudget ν s and R = max(1,√T₀) √μ₀(univ) in the light weight, the operator norms are at most M R and M, respectively.

**Formal proof.** Use the physical light coordinates and build the marked total pivot. Zeroth observations separate the scalar jets. Scaling the state removes the reference cost from the interaction estimate and yields a bounded bilinear map.

**Scope.** The observation is a scalar moment. It does not by itself establish the perturbed flux estimates.

Lean declaration `DufetelleMath.MathematicalFinance.cirPairedEnergyJet_markedMoment`
after `import DufetelleMath.MathematicalFinance.CIRPairedMarkedMoment`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPairedMarkedMoment.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic normalized vertical source on the physical two-weight domain

`dfm.finance.cir-analytic-vertical-flux` · Level B · Certified

**Hypotheses.** Shape ν above one, positive rate, T ≥ 0, locally finite energy measures, arbitrary paired order n, factor directions and a paired energy state.

**Conclusion.** The full vertical flux is jointly analytic in the direction p and state u. It equals L(Φξ p)+F(Φξ p,u), with operator norms bounded by C√T and C respectively where C = cirTotalVerticalFluxConstant ν rate 1. Every realized weak price derivative and the explicit bound on the full source are retained.

**Formal proof.** The heavy order-zero observation determines the entire paired source. Reading the odd part at ξ=1 isolates the linear coefficient dependence. Affine dependence on the state and the unit-ball estimate give the two bounded operators, then the analytic transformation recovers all coefficients.

**Scope.** The result concerns the additional vertical factor current. It does not construct the full joint price and covariance perturbations.

Lean declaration `DufetelleMath.MathematicalFinance.cirPairedEnergyJet_analyticVerticalFlux`
after `import DufetelleMath.MathematicalFinance.CIRAnalyticVerticalFlux`. [Lean source](../DufetelleMath/MathematicalFinance/CIRAnalyticVerticalFlux.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic perturbation of the compensated Gaussian normalized system

`dfm.finance.cir-compensated-perturbed-branch` · Level B · Certified

**Hypotheses.** Shape ν above one, positive rate, volatility, variance and horizon, b above one and variance below the compensated higher inverse cap. Integer order n at least two.

**Conclusion.** Every positive initial interval admits a locally unique analytic normalized state for small relative market and coefficient parameters, with a common state radius. The scalar denominator, quotient and principal root are positive. The marked variance moment is realized on each band at every time.

**Formal proof.** Use the compensated inverse with negative sign on the normalized divergence, the vanishing center and the three analytic flux corrections. Continue the scalar identities at zero perturbation and use positivity to eliminate the scalar pair from local uniqueness.

**Scope.** The parameter neighborhood can depend on the interval. Positivity of the total density, construction of the law and perturbed prices are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_perturbedPhysicalBranches`
after `import DufetelleMath.MathematicalFinance.CIRPerturbedPhysicalBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPerturbedPhysicalBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic perturbation of the stationary normalized system with variable correlation

`dfm.finance.cir-stationary-perturbed-branch` · Level B · Certified

**Hypotheses.** Shape ν and b above one, positive rate, volatility, horizon and variance below the pointwise stationary cap. Order s at least four. Correlation is continuous in time at each price, bounded by r below one in absolute value, with bounded price derivatives through s+3.

**Conclusion.** There is a positive duration with a common state radius for all shorter positive initial intervals. Each admits an analytic normalized state and positive scalar quotient and root near zero perturbation. Local uniqueness of the state does not require a separate smallness bound on competing positive scalar profiles.

**Formal proof.** Apply the two-weight inverse to the signed sum of the reference source, the stationary center and the perturbed fluxes. The square-root duration estimate controls the center independently of the shorter interval. Use the marked moment and positivity to select the scalar profiles.

**Scope.** The parameter neighborhood can depend on the interval. Positivity of the density, the law and pricing for the perturbed model are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_perturbedPhysicalBranches`
after `import DufetelleMath.MathematicalFinance.CIRPerturbedPhysicalBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPerturbedPhysicalBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic propagation of a frozen CIR physical pivot

`dfm.finance.cir-frozen-analytic-pivot-propagation` · Level B · Certified

**Hypotheses.** The six compact-time CIR coefficient paths depend analytically on the parameter. At the reference, the local evolution is invertible and satisfies Gårding coercivity in the chosen stationary weight.

**Conclusion.** The homogeneous terminal propagator on the physical density pivot is analytic near the reference. The neighboring zero-trace equations remain invertible and inherit a common half-margin energy estimate.

**Formal proof.** The physical flux pairings are polynomial in their bounded Bochner fields. Neumann inversion and the open energy estimate give uniform local solvability. The exact weak trace correction identifies the terminal propagator.

**Scope.** The theorem describes the frozen evolution in the density pivot, under the reference inverse and energy hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.exists_analytic_cirLocalPivotTerminal`
after `import DufetelleMath.MathematicalFinance.CIRAnalyticLocalPivotTerminal`. [Lean source](../DufetelleMath/MathematicalFinance/CIRAnalyticLocalPivotTerminal.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic reciprocal and square root for uniform scalar CIR price jets

`dfm.finance.cir-uniform-scalar-time-algebra` · Level B · Certified

**Hypotheses.** A nonnegative finite horizon and integer order s ≥ 2. Compatible scalar jets have continuous weighted pivot traces up to order s and square-integrable derivatives up to order s + 1, uniformly over integer price centers.

**Conclusion.** Pointwise multiplication is bounded in the original mixed norm with a constant depending only on s. In the equivalent submultiplicative norm the reciprocal and square root of one plus a perturbation have convergent power series on the open unit ball. At each date and price they agree with the ordinary real reciprocal and positive square root.

**Formal proof.** Choose common bounded representatives of the lower derivatives. Apply the weighted Leibniz estimate at each center, assemble the compatible product traces and use faithful pointwise evaluation. Contractivity of real characters identifies the branches of the two series.

**Scope.** The scalar product estimate does not include multiplication by an energy state with a factor variable. The nonlinear calibrated branch requires this additional mixed estimate.

Lean declaration `DufetelleMath.MathematicalFinance.cirScalarPriceTimeAlgebra_unit_series`
after `import DufetelleMath.MathematicalFinance.CIRScalarPriceTimeAlgebra`. [Lean source](../DufetelleMath/MathematicalFinance/CIRScalarPriceTimeAlgebra.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic relative CIR flux profiles and their first variations

`dfm.finance.cir-relative-flux-variation` · Level B · Certified

**Hypotheses.** The density, local variance, marginal density and marginal moment increments are continuous linear maps into a commutative real or complex Banach algebra.

**Conclusion.** The normalized horizontal and covariance profiles are analytic at the reference. Their first variations add the full quotient correction and half of it, respectively, to the relative density increment.

**Formal proof.** Evaluate the first binomial coefficients and differentiate the inverse identity and the normalized products.

**Scope.** The Banach algebra calculation leaves multiplication estimates in the closed physical energy graphs and construction of the calibrated branch open.

Lean declaration `DufetelleMath.MathematicalFinance.BanachLSV.cirRelativeFluxProfiles_analytic_and_deriv`
after `import DufetelleMath.MathematicalFinance.CIRRelativeFluxProfiles`. [Lean source](../DufetelleMath/MathematicalFinance/CIRRelativeFluxProfiles.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic relative fields for the compensated CIR forward law

`dfm.finance.cir-compensated-forward-increments` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν > 1, positive rate and volatility of volatility, price parameter b > 1, positive reference variance below the compensated local cap. Finite jet index n ≥ 2 and a prescribed positive tolerance.

**Conclusion.** There is a common positive market radius for all positive initial subintervals and a positive tolerance below the requested bound or equal to it. The solution and both relative increments are analytic in the market, obey the jet tolerance and realize the same joint and projected forward equations through the observed moments.

**Formal proof.** Retain the two analytic auxiliary components of the quadratic solution. Uniqueness of the preconditioned branch, faithfulness of the scalar traces and the positive root identify them. The zero center permits the entire prescribed horizon.

**Scope.** The result concerns the analytic states and their laws at individual dates. Identification of a marked payoff with a path expectation is separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_forwardIncrements`
after `import DufetelleMath.MathematicalFinance.CIRForwardIncrementFamilies`. [Lean source](../DufetelleMath/MathematicalFinance/CIRForwardIncrementFamilies.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic relative fields for the stationary CIR forward law

`dfm.finance.cir-stationary-forward-increments` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν > 1, positive rate and volatility of volatility, b > 1 and positive variance below the stationary local cap. Price order s ≥ 4, pointwise continuous correlation in time with absolute bound strictly below one and uniformly bounded spatial derivatives through s+3. Positive target tolerance.

**Conclusion.** A positive common duration and a market radius give analytic states and analytic relative increments on all shorter positive initial intervals. The increments obey the prescribed tolerance in the stated scalar normalization and agree with every calibrated profile for that state. Both forward equations hold.

**Formal proof.** Impose a common smallness budget before choosing the duration. The stationary center obeys a square-root time estimate. Use the analytic quadratic pair and identify its components by uniqueness and moment traces.

**Scope.** The duration and market radius may depend on the derivative order. The variance cap is independent of this order. A path-space interpretation requires further analysis.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_forwardIncrements`
after `import DufetelleMath.MathematicalFinance.CIRForwardIncrementFamilies`. [Lean source](../DufetelleMath/MathematicalFinance/CIRForwardIncrementFamilies.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic variance quotient and square root for a joint physical perturbation

`dfm.finance.cir-physical-marked-expansion` · Level B · Certified

**Hypotheses.** The paired marked moment hypotheses with scalar order s = n+1 at least two. The market increment belongs to the physical scalar algebra.

**Conclusion.** One neighborhood gives three strictly positive factors and the positive quotient (1+h)(1+πu)/(1+π(mu)+π[m eᵥ(1+u)]) together with its positive square root. Their derivatives at zero are h+πu−π(mu)−π(m eᵥ) and half this value. Both remainders satisfy quadratic and two-point difference estimates. An explicit sufficient norm bound places the denominator between 1/2 and 3/2 at every time and price.

**Formal proof.** Use the two existing physical projections and the linear plus bilinear marked projection. Compose with the analytic profile in the scalar algebra. The bilinear part has zero derivative at the origin. Apply the local analytic difference bound and the pointwise evaluation estimate.

**Scope.** The local Taylor radius is existential. The profile condition (P3) still requires price-independent variance perturbations. The full perturbed branch is separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirPairedEnergyJet_markedExpansion`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalMarkedExpansion`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalMarkedExpansion.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic volatility transformation in the Euler derivative norm

`dfm.finance.cir-factor-square` · Level B · Certified

**Hypotheses.** Factor directions consist of smooth volatility and drift increments e and b on the open positive half-line with e, b and y∂ᵧe bounded and continuous in time at every positive factor level. The three coordinates have a canonical zero extension.

**Conclusion.** The map Φξ sending (e,b) to (ξ²(e+e²/2),b) is analytic everywhere in the supremum norm of the three coordinates. Its Euler derivative is ξ²(1+e)y∂ᵧe. The odd part at ξ=1 is the identity.

**Formal proof.** Reconstruct the projections and the bilinear product by bounded coordinate observations. The product rule controls the Euler coordinate and gives the quadratic transformation on the normed direction space.

**Scope.** Only the factor coefficients enter this transformation.

Lean declaration `DufetelleMath.MathematicalFinance.cirFactorSquare_analyticAt`
after `import DufetelleMath.MathematicalFinance.CIRFactorSquare`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFactorSquare.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Assembly of normalized weak fluxes in the two-weight CIR source space

`dfm.finance.cir-paired-flux-assembly` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, locally finite energy measures, and two normalized components given by compatible weak price jets in the physical pivots of light order n + 1 and heavy order n.

**Conclusion.** One member of the native two-weight source space realizes every normalized component at every derivative order and price center. Its norm is at most the maximum of the sums of the two component bounds at each weight.

**Formal proof.** Pair the components in square time. Pass from interior weak derivatives to the Bochner tests of the finite jet graph. Use equality after restriction at each shared order to obtain membership in the compatible source submodule.

**Scope.** The result assembles data in the domain of the reinforced inverse. It imposes no uniqueness on flux representations of a distribution.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirPairedFluxJet_of_pivots`
after `import DufetelleMath.MathematicalFinance.CIRPairedFluxAssembly`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPairedFluxAssembly.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Backward adjoint for finite Borel marks and analytic CIR interval actions

`dfm.finance.cir-marked-action-adjoint` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, a closed CIR graph on a fixed band and weight. The finite interval actions on time L² energy states are analytic at the reference market and satisfy a common Gårding estimate there. The initial pivot data are analytic. Marks are measurable and essentially bounded, and the terminal payoff is a bounded linear functional.

**Conclusion.** A common market neighborhood has interval terminal operators determined by unique weak solutions. The marked payoff is analytic and its continuous derivative is the sum of a backward initial-state pairing and the accumulated market sensitivities. A local quadratic price remainder holds.

**Formal proof.** Correct a Riesz reference lift by a zero-trace solve and evaluate the trace at each endpoint. Apply the chain rule in reverse order to the bounded marking operators and analytic terminal propagators.

**Scope.** This is a result about variational propagators. Instantiation for the two calibrated coefficient families, identification with path expectations and the explicit complex-ball envelope require additional arguments.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirMarkedActionAdjoint`
after `import DufetelleMath.MathematicalFinance.CIRMarkedActionAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMarkedActionAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Bochner price increments of the normalized physical CIR flux source

`dfm.finance.cir-bochner-physical-flux-price-increment` · Level B · Certified

**Hypotheses.** The time paths of the two scores are continuous and uniformly bounded, with essential first-order price increment bounds. The normalized flux pair is square-integrable in time and the price shift has magnitude at most one.

**Conclusion.** The physical dual source increment is bounded by the normalized flux pair increment times the shifted source operator bound, plus a first-order term depending on the score defects and the original normalized flux pair.

**Formal proof.** Transpose the weighted price translation through the corrected flux tests, transport the two score changes as bounded multiplication operators, and apply the Bochner source operator difference estimate.

**Scope.** The flux pair increment remains an explicit data term in the bound.

Lean declaration `DufetelleMath.MathematicalFinance.norm_cirBochnerPhysicalFluxSource_priceShift_sub_le`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalBochnerFluxIncrement`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalBochnerFluxIncrement.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Bounded linear action of the joint price and covariance currents

`dfm.finance.cir-joint-current-action` · Level B · Certified

**Hypotheses.** Light CIR energy graph with shape above one and positive rate. The four coefficient classes depend linearly and continuously on a parameter. For each parameter assume jointly measurable representatives and the indicated essential bounds, with a bounded measurable price score.

**Conclusion.** One bounded linear map sends the parameter to the action on square-integrable energy paths. Its slices represent the physical current on the closed graph. The same coefficient bound controls the spatial form and the time action.

**Formal proof.** Pair the two fluxes against the graph test coordinates. Measurability of these scalar pairings permits a time action. Uniqueness of representation gives linearity and the uniform spatial estimate gives the operator bound.

**Scope.** This is an operator theorem for prescribed measurable classes. The physical coefficient identification is a separate step.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirJointCurrentAction`
after `import DufetelleMath.MathematicalFinance.CIRJointCurrentAction`. [Lean source](../DufetelleMath/MathematicalFinance/CIRJointCurrentAction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Bounded linear factor moments of the two-weight physical energy jet

`dfm.finance.cir-paired-linear-moment` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate and time horizon, locally finite energy measures and physical order n. The smooth factor profile ψ and horizontal profile ψx are square integrable under the gamma law and satisfy ψx √m = ψ almost everywhere.

**Conclusion.** One bounded real-linear operator sends the paired state to the scalar time jet of order s = n + 1 and realizes the factor pairing through s at every date and localization center. Its norm is at most max(A, (s + 2) max(A,D)), where A and D are the gamma L² norms of ψ and ψx.

**Formal proof.** Use the light coordinates and pivot compatibility of the physical pair to assemble the scalar jet, including the square-time derivative of order s + 1. Its order-zero continuous traces determine the entire jet. Linearity of the observed moment and the uniform bound give the continuous linear operator.

**Scope.** This projection is defined on a positive time horizon. The bound is independent of its length. It concerns gamma moments of the relative physical state.

Lean declaration `DufetelleMath.MathematicalFinance.hasCIRPairedMoment_of_profile`
after `import DufetelleMath.MathematicalFinance.CIRPairedMomentLinear`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPairedMomentLinear.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### CIR Gårding estimates at the compensated Gaussian reference

`dfm.finance.cir-compensated-gaussian-garding` · Level B · Certified

**Hypotheses.** Positive CIR rate and volatility parameter, gamma shape above one, tail parameter at least one, and strictly positive constant variance below a common cap.

**Conclusion.** The compensated physical coefficient paths satisfy the centered light and both local Gårding estimates for all centers and horizons.

**Formal proof.** The quotient rule and the Gaussian heat identity bound the relative jets through the trace. Their exact physical profiles meet the common hypotheses of the centered and local Gårding estimates.

**Scope.** The estimates concern the order-zero forms along the compensated Gaussian reference.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCompensatedGaussianGarding`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianGarding`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianGarding.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### CIR calibration fluxes with a first moment

`dfm.calibration.cir-flux-limit` · Level B · Certified

**Hypotheses.** A limit of a CIR approximation sequence with superlinear confinement.

**Conclusion.** The price, drift, factor and mixed fluxes converge in spacetime L¹ along one extraction.

**Formal proof.** Truncate linear multipliers with the superlinear potential, identify the normalized conditional density and use square-root products for the mixed flux.

**Scope.** This result controls fluxes and does not imply convergence of their derivatives.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.generator_fluxes`
after `import LSV.Calibration.CIR.FluxLimit`. [Lean source](../LSV/Calibration/CIR/FluxLimit.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### CIR calibration with a common superlinear potential and one initial moment

`dfm.calibration.cir-linear-family` · Level B · Certified

**Hypotheses.** A spatially Lipschitz target and correlation, integrable initial price, nonnegative initial factor with finite first moment and time power at least two.

**Conclusion.** A single potential and signed energy bound (44) work for solutions at every spatially averaged target.

**Formal proof.** Use the same potential throughout, pass to the rank limit at each fixed target and retain the signed pairing with its time score.

**Scope.** Uniform control of the signed pairing is a separate step. The strong limit theorem requires bounded energy and time power at least the CIR index.

Lean declaration `LSV.Calibration.CIR.Regularization.select_linear`
after `import LSV.Calibration.CIR.LinearFamily`. [Lean source](../LSV/Calibration/CIR/LinearFamily.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### CIR calibration with unweighted strip energy under the temporal score condition

`dfm.calibration.cir-time-score-energy` · Level B · Certified

**Hypotheses.** Spatially Lipschitz correlation with a uniform gap, elliptic Lipschitz target satisfying (T), nonnegative integrable initial factor and integrable initial price.

**Conclusion.** A calibrated weak solution with both unweighted root bounds (1.4) on every positive time strip.

**Formal proof.** Pass the gradients to the limit with a time power at least two and remove that power on strips.

**Scope.** This is the weak existence and regularity assertion of Theorem 2(i).

Lean declaration `LSV.Calibration.CIR.weak_time_score`
after `import LSV.Calibration.CIR.WeakEnergy`. [Lean source](../LSV/Calibration/CIR/WeakEnergy.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### CIR calibration with weighted root derivatives, Theorem 1

`dfm.calibration.cir-weak-existence` · Level B · Certified

**Hypotheses.** Positive CIR parameters, elliptic Lipschitz target, bounded Borel correlation with a strict uniform gap, nonnegative initial factor of moment order b > 1 + 1/min(ν,1), integrable initial price.

**Conclusion.** A calibrated weak solution on the closed half-line with the two weighted root derivative bounds (1.3).

**Formal proof.** Identify the weak limits of the weighted gradients by interior integration by parts on the strong density subsequence.

**Scope.** The derivatives are interior derivatives of two different roots. Paths may touch zero.

Lean declaration `LSV.Calibration.CIR.weak_existence`
after `import LSV.Calibration.CIR.WeakEnergy`. [Lean source](../LSV/Calibration/CIR/WeakEnergy.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### CIR compensation identity (41) for arbitrary continuous cutoffs

`dfm.calibration.cir-young-compensation` · Level B · Certified

**Hypotheses.** An extracted Young limit, an integrable initial factor, a smooth compact factor test and a continuous compact cutoff supported at strictly positive dates.

**Conclusion.** The space-time integral of the squared cutoff times the product of the two centered projected fields tends to zero.

**Formal proof.** First obtain cancellation for separated cutoffs. After proving concentration, use the weighted covariance limit with the price-density weight of the cutoff.

**Scope.** The fields and the centering depend on the chosen subsequence.

Lean declaration `LSV.Calibration.CIR.FirstMoment.Young.full_forty_one`
after `import LSV.Calibration.CIR.CenteredIdentity`. [Lean source](../LSV/Calibration/CIR/CenteredIdentity.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### CIR evolution inverse for continuous physical coefficient families

`dfm.finance.cir-continuous-coefficient-evolution-inverse` · Level B · Certified

**Hypotheses.** The six stationary CIR coefficients are continuous in their essential supremum norms and the actual full spatial form satisfies the common Gårding inequality on zero original marginal states.

**Conclusion.** The centered zero-trace CIR graph is continuously equivalent to the Bochner space of dual source fields by the physical evolution operator, with the stated quantitative inverse bound.

**Formal proof.** Assemble the continuous physical form, bound it by its compact-time supremum, and apply the fixed-pivot Gårding inverse after restriction to the centered graph.

**Scope.** This inverse assumes a common spatial Gårding bound and a fixed stationary factor weight.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCenteredEvolutionEquiv_of_continuousCoefficients`
after `import DufetelleMath.MathematicalFinance.CIRContinuousCoefficientEvolution`. [Lean source](../DufetelleMath/MathematicalFinance/CIRContinuousCoefficientEvolution.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### CIR generator identity after every finite observation history

`dfm.finance.cir-history-generator` · Level B · Certified

**Hypotheses.** Shape ν above one, positive rate, nonnegative horizon, regular product reference, CIR pricing evolution and a path law with the corresponding history densities. IsCIRPricingEvolution.coordinateLaw constructs such a law.

**Conclusion.** After restriction to arbitrary finitely many Borel observations up to and including the starting date, each compact smooth test has expected increment equal to the integrated generator expectation. The integrand is integrable over every ordered date interval.

**Formal proof.** Propagate the nonnegative pivot density of the restricted history. Rewrite physical expectations with respect to the product references and apply the signed evolution equation. The time translation uses the original clock throughout the interval.

**Scope.** This identity on the product space still requires a continuous realization and uniqueness before identifying the frozen diffusion.

Lean declaration `DufetelleMath.MathematicalFinance.HasCIRHistoryEvolution.generator`
after `import DufetelleMath.MathematicalFinance.CIRHistoryGenerator`. [Lean source](../DufetelleMath/MathematicalFinance/CIRHistoryGenerator.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### CIR integrated equation for ambient tests

`dfm.calibration.cir-integrated-equation` · Level B · Certified

**Hypotheses.** A CIR sequence selected for a countable smooth core and its joint limit.

**Conclusion.** Equation (7.2) holds at each date for all compactly supported smooth tests on the plane, including tests nonzero at the boundary.

**Formal proof.** Identify the finite-rank currents, pass to the limit in the corrected moments and approximate the six test components.

**Scope.** This is a statement on the curve of laws before superposition.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.balance`
after `import LSV.Calibration.CIR.Equation`. [Lean source](../LSV/Calibration/CIR/Equation.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### CIR joint density compactness without a second moment

`dfm.calibration.cir-strong-density` · Level B · Certified

**Hypotheses.** A CIR approximation sequence with either energy bound and a countable smooth core.

**Conclusion.** A single strict extraction converges narrowly at every date and in spacetime L¹ to a Borel density representing the limit curve almost everywhere in time.

**Formal proof.** Compare truncated common price mass, bound vertical drops away from the boundary, smooth on the plane and apply Scheffé and completeness.

**Scope.** Density identification holds for almost every time. The initial measure may charge zero.

Lean declaration `LSV.Calibration.CIR.Sequence.limit_exists`
after `import LSV.Calibration.CIR.LimitCurve`. [Lean source](../LSV/Calibration/CIR/LimitCurve.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Calibrated CIR Fokker–Planck evolution with a first initial factor moment

`dfm.calibration.cir-first-joint-existence` · Level B · Certified

**Hypotheses.** A market satisfying (H) and (R), positive CIR parameters and an initial joint law with integrable exponential price and nonnegative integrable factor.

**Conclusion.** There is a narrowly continuous curve of laws with the prescribed prices, the conditional first moment and the nonlinear joint balance on every ambient smooth compact test at every date.

**Formal proof.** Combine the truncation construction and concentration with strong convergence of the conditional generator. Disintegrate the space-time law and integrate over every past time interval.

**Scope.** This is the measure-valued equation in Section 7.9. It does not assert absolute continuity of the joint occupation measure or a path realization.

Lean declaration `LSV.Calibration.CIR.FirstMoment.joint_existence`
after `import LSV.Calibration.CIR.JointExistence`. [Lean source](../LSV/Calibration/CIR/JointExistence.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Calibrated path law for a scalar price curve with score estimates

`dfm.calibration.weak-score` · Level B · Certified

**Hypotheses.** V5 factor bounds, initial law and scalar coupling satisfying the price equation with constant exponential moment, ScoreData and scale condition (9).

**Conclusion.** A single continuous law realizes the calibrated Itô equations, simultaneous non-exit, the true price martingale and both estimates in (14).

**Formal proof.** Pass to the density limit and apply time-changed superposition. Control the log potential on past events and reconstruct both Brownian drivers.

**Scope.** Requires the scalar score input for the selected curve.

Lean declaration `LSV.Calibration.V5.weak_of_score`
after `import LSV.Calibration.V5.WeakSolution`. [Lean source](../LSV/Calibration/V5/WeakSolution.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Calibrated path marginals on the compensated CIR market branch

`dfm.finance.cir-compensated-joint-branch` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one, positive variance below the compensated cap, finite jet index n ≥ 2.

**Conclusion.** Every market in the open ball carries a continuous law solving the martingale problem and staying in the interior. Its joint distribution at each date equals the calibrated forward law with density Q times the stationary factor density times the total state. All signed product expectations and their adjoints refer to this same law.

**Formal proof.** The two logarithmic derivatives of a positive reference determine the score and reaction of the physical action. Use uniqueness of the shifted pivot solution on the whole horizon and then restrict its trace. Transport the unit density by the realized kernels. Matching both observed moments identifies the increments used in the original flux decomposition.

**Scope.** The full horizon is allowed. Uniqueness in law for the frozen coefficients remains separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_jointBranch`
after `import DufetelleMath.MathematicalFinance.CIRJointBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRJointBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Calibrated path marginals on the stationary CIR market branch

`dfm.finance.cir-stationary-joint-branch` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one and positive variance below the stationary cap. Order s ≥ 4, pointwise time continuity of correlation, strict uniform bound below one in absolute value and bounded price derivatives through order s+3.

**Conclusion.** Every market in the open ball carries a continuous law solving the martingale problem and staying in the interior. Its joint distribution at each date equals the calibrated forward law with density Q times the stationary factor density times the total state. All signed product expectations and their adjoints refer to this same law.

**Formal proof.** The two logarithmic derivatives of a positive reference determine the score and reaction of the physical action. Use uniqueness of the shifted pivot solution on the whole horizon and then restrict its trace. Transport the unit density by the realized kernels. Matching both observed moments identifies the increments used in the original flux decomposition.

**Scope.** The duration and market radius may depend on the order. The variance cap remains unchanged. Uniqueness in law for the frozen coefficients remains separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_jointBranch`
after `import DufetelleMath.MathematicalFinance.CIRJointBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRJointBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Calibrated plane equation with a variable correlation gap

`dfm.calibration.plane-equation` · Level B · Certified

**Hypotheses.** V5 target, potential, directions, bounds and initial law, with a coupled scalar price law satisfying its equation and ScoreData.

**Conclusion.** A continuous curve of probability measures and a nonnegative Borel density solve the calibrated equation at every date for all smooth ambient tests of compact support.

**Formal proof.** Pass all four currents through the same strong limit, recover the Borel quotient and extend the balance by density of test jets.

**Scope.** The scalar score estimate is an input. Superposition and realization by Brownian drivers are separate.

Lean declaration `LSV.Calibration.V5.equation_exists`
after `import LSV.Calibration.V5.Equation`. [Lean source](../LSV/Calibration/V5/Equation.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Calibrated weak existence with a smooth scalar target and variable correlation gap

`dfm.calibration.weak-smooth` · Level B · Certified

**Hypotheses.** V5 data with SecondDerivative for the scalar target and (9) for the corresponding scalar couplings.

**Conclusion.** Existence of a calibrated weak solution with all the path, marginal and Sobolev conclusions of Theorem 1.

**Formal proof.** Construct the scalar score and initial coupling, then use weak existence with prescribed scalar score estimates.

**Scope.** The assumption on the second derivative excludes the corner in Remark 2.

Lean declaration `LSV.Calibration.V5.weak_smooth`
after `import LSV.Calibration.V5.WeakSolution`. [Lean source](../LSV/Calibration/V5/WeakSolution.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Calibration with a CIR factor for Heston, 3/2 and mixed 4/2

`dfm.calibration.cir-loadings` · Level B · Certified

**Hypotheses.** (H), positive CIR parameters, constant correlation of modulus below one, nonnegative loadings of positive sum, positive initial factor, finite initial price and factor moments of orders m and -p with 0 < p < nu - 1 and m > (1+p)/p.

**Conclusion.** Exact weak calibration and strong realization at the selected law with beta ceiling (1/m + 1/(1+p))^(-1).

**Formal proof.** Use the inverse power gained from the CIR generator, both directions of the variance ratio and local uniqueness on the open ray.

**Scope.** Uses the CIR coordinate. No uniqueness of the nonlinear law is asserted.

Lean declaration `LSV.Calibration.V5.CIRLoading.Orders.existence`
after `import LSV.Calibration.V5.CIRLoadingTheorem`. [Lean source](../LSV/Calibration/V5/CIRLoadingTheorem.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Cancellation of the compensated Gaussian center in the closed energy dual

`dfm.finance.cir-compensated-center-zero` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, positive reference variance and ξ, b ≥ 1, either factor weight and an energy state with value one and zero horizontal and vertical derivatives.

**Conclusion.** At every date, the compensated Gaussian local form vanishes on the constant trial state for every test of finite energy and every vertical test score.

**Formal proof.** The covariance equals the normalized drift divided by ν. The remaining drift and the reaction combine with the localized test score to form a full price derivative. Integrate first on the compact core and extend the dual identity by density. The light Bochner coefficient representatives agree almost everywhere.

**Scope.** This cancellation holds at the compensated center. A nonzero stationary forcing is retained at the other reference.

Lean declaration `DufetelleMath.MathematicalFinance.cirGaussianCompensated_localSpatialForm_constant_one_zero`
after `import DufetelleMath.MathematicalFinance.CIRZeroCenter`. [Lean source](../DufetelleMath/MathematicalFinance/CIRZeroCenter.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Capped reset put as an integral of double-mark prices

`dfm.lsv.threshold-reset-put-mark-prices` · Level B · Certified

**Hypotheses.** Any finite joint measure of reset and terminal log-prices and a fixed reset threshold.

**Conclusion.** The capped reset put price is the integral of the prices of products of a reset mark and a terminal digital mark.

**Formal proof.** Integrate the exponential on the interval between the terminal and reset log-prices. The resulting payoff lies between zero and one and bounds the integral of the absolute marks, yielding product integrability and Fubini.

**Scope.** The statement takes the joint law as input.

Lean declaration `DufetelleMath.MathematicalFinance.integral_thresholdResetPut_eq_integral_markPrices`
after `import DufetelleMath.MathematicalFinance.ThresholdResetPutMarks`. [Lean source](../DufetelleMath/MathematicalFinance/ThresholdResetPutMarks.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Causal two-weight physical inverse at a compensated Gaussian reference

`dfm.finance.cir-compensated-higher-physical-inverse` · Level B · Certified

**Hypotheses.** Positive variance below the compensated cutoff, initial price exponent b > 1, shape ν > 1, positive rate and volatility parameter ξ. The finite horizon and derivative order n are arbitrary.

**Conclusion.** On each initial interval the compatible flux space maps continuously and linearly to zero-trace states of light order n+1 and heavy order n. The operator norm bound is common to the intervals. Equal past fluxes give equal past states, including all traces.

**Formal proof.** Solve the light equation, insert its projected rank-one load in the heavy equation, and identify the states by uniqueness. Assemble the bounded translated derivatives using the separating weak jet coordinates. Restriction of the graph equations gives causality.

**Scope.** This is the linear inverse at the fixed reference. Existence of the nonlinear calibrated branch requires separate estimates.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_higherPhysicalInverse`
after `import DufetelleMath.MathematicalFinance.CIRHigherPhysicalInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRHigherPhysicalInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Causal two-weight physical inverse at the stationary initial profile

`dfm.finance.cir-stationary-initial-higher-physical-inverse` · Level B · Certified

**Hypotheses.** Initial exponent b > 1, shape ν > 1, positive rate and ξ. The correlation path is continuous in the supremum norm on bounded continuous price profiles, bounded in modulus by r < 1 and has bounded price derivatives through s+3, with s ≥ 4. The variance is positive below the first-derivative cutoff.

**Conclusion.** At light order s and heavy order s−1 the physical flux-to-state map is continuous, linear and causal. One norm bound works for every initial interval. The positive cutoff is independent of s and of any higher derivative budget.

**Formal proof.** The correlation and its first price derivative determine the cutoff for the two graph inverses. Higher derivatives control the translated equations. Center and weight compatibility give a single bounded operator, whose restriction is fixed by uniqueness.

**Scope.** Time continuity is in the uniform topology. The theorem does not deduce that property from pointwise time continuity or assert the nonlinear calibrated branch.

Lean declaration `DufetelleMath.MathematicalFinance.cirStationaryInitial_higherPhysicalInverse`
after `import DufetelleMath.MathematicalFinance.CIRHigherPhysicalInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRHigherPhysicalInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Center transport of the stationary physical CIR solves

`dfm.finance.cir-stationary-physical-solve-center-transport` · Level B · Certified

**Hypotheses.** Matching normalized flux representatives at two centers and injectivity of the stationary complete light evolution.

**Conclusion.** The complete light solutions give the same state after recentering. The companion theorem transports the ranked heavy solve when its light states match.

**Formal proof.** Recenter the stationary signed test score and use the exact representative equalities for the common drift, covariance, and zero reaction.

**Scope.** This transport concerns the order-zero equations at fixed correlation.

Lean declaration `DufetelleMath.MathematicalFinance.cirStationaryInitialPriceLightSolve_changeCenter`
after `import DufetelleMath.MathematicalFinance.CIRStationaryInitialPricePhysicalSolveCenters`. [Lean source](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPricePhysicalSolveCenters.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Centered CIR kernel transport under gamma tilt

`dfm.finance.cir-moving-centered-kernel` · Level B · Certified · Definition

**Hypotheses.** The CIR shape exceeds one, the rate is positive and the stationary gamma tilt is nonnegative.

**Conclusion.** The stationary and conjugated centered kernels are equivalent by a bounded linear correction through the constant marginal section at either energy weight.

**Formal proof.** Undo the exponential conjugation by bounded factor multiplication in the energy graph. The original gamma average of the inverse tilt gives the positive normalization of the shared section.

**Scope.** The equivalence is for a given tilt. A moving parabolic equation requires the time derivative of the transformed test and uniform current budgets.

Lean declaration `DufetelleMath.MathematicalFinance.cirMovingCenteredKernelEquiv`
after `import DufetelleMath.MathematicalFinance.CIRMovingCenteredKernel`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMovingCenteredKernel.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Centered horizontal energy on a tilted gamma pivot

`dfm.finance.cir-tilted-horizontal-coercivity` · Level B · Certified

**Hypotheses.** The gamma shape is above one, the rate is positive, and the nonnegative tilt is at most a quarter of the rate. The test has zero mean under the un-tilted density and the stated weighted first and second moments exist.

**Conclusion.** The original uncentered horizontal energy in the moving pivot is bounded by the centered horizontal energy times the explicit constant given by the reference shape.

**Formal proof.** Compute the likelihood-ratio moment against the normalized size-biased tilted density and apply its sharp centered comparison. Reattach the common normalization of the energy.

**Scope.** Application to the full operator also needs the physical current bounds and the closed energy domain.

Lean declaration `DufetelleMath.MathematicalFinance.gammaTilt_horizontal_centered_energy_le`
after `import DufetelleMath.MathematicalFinance.CIRMovingGammaEnergy`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMovingGammaEnergy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Centered principal coercivity of the closed CIR energy graph

`dfm.finance.cir-closed-centered-principal-coercivity` · Level B · Certified

**Hypotheses.** The gamma shape exceeds one. The state has zero original gamma marginal in the light stationary energy graph. The absolute correlation is bounded by r ≤ 1.

**Conclusion.** The centered coupled principal energy controls the full horizontal and vertical energies with margin (1−r)/2 and the exact horizontal factor (ν−1)/ν.

**Formal proof.** The inverse square-root pairing with the price jet is the weak derivative of the marginal and vanishes. Apply the gamma centered energy inequality on almost every fibre and integrate the correlation quadratic estimate.

**Scope.** The estimate treats the light stationary principal form. Lower-order currents, time evolution, and changes of pivot need their separate budgets.

Lean declaration `DufetelleMath.MathematicalFinance.cirClosedCenteredPrincipal_coercivity`
after `import DufetelleMath.MathematicalFinance.CIRClosedPrincipalEnergy`. [Lean source](../DufetelleMath/MathematicalFinance/CIRClosedPrincipalEnergy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Change of localization center in the physical CIR weak equation

`dfm.finance.cir-local-weak-evolution-center-transport` · Level B · Certified

**Hypotheses.** The CIR shape is greater than one. The bounded measurable physical coefficient fields agree in both stationary price centers. The horizontal test score includes the derivative of the price weight ratio.

**Conclusion.** The state and dual load maps intertwine the physical local zero-trace evolution operators at the two centers. The associated continuous traces are consistent under the same change of center.

**Formal proof.** The ratio of the two weights supplies the test transpose and intertwines the pivot masses. The score shift cancels its derivative in the horizontal flux, leaving the normalized vertical flux and order-zero pairings unchanged.

**Scope.** The operator identity is for the local CIR equation at one fixed stationary factor weight.

Lean declaration `DufetelleMath.MathematicalFinance.cirLocalPhysicalEvolution_changeCenter`
after `import DufetelleMath.MathematicalFinance.CIRLocalEvolutionCenterTransport`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLocalEvolutionCenterTransport.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Common Feller and correlation margins for normed CIR perturbations

`dfm.finance.cir-perturbed-coefficient-ball` · Level B · Certified

**Hypotheses.** Shape ν above one, positive rate and volatility, reference correlation bound r strictly below one. Set κ = ξ² rate / 2 and θ = ν / rate.

**Conclusion.** One positive radius δ at most one half, independent of order and time horizon, keeps r+δ strictly below one and retains at least half the strict Feller margin. On the coefficient ball it controls volatility, drift, variance and correlation and gives the inverse power generator inequality on the full admissible exponent interval.

**Formal proof.** Intersect the scalar Feller budget with half the available correlation margin. Apply the coordinate estimates in the product supremum norm, then the drift and diffusion comparisons.

**Scope.** These are coefficient and generator bounds. The law and its positivity require an evolution argument.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirPerturbedCoefficientBall`
after `import DufetelleMath.MathematicalFinance.CIRPerturbedCoefficientBall`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPerturbedCoefficientBall.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Common lower-tail estimate in the dynamic criterion

`dfm.calibration.cir-dynamic-boundary` · Level B · Certified

**Hypotheses.** Quadratic construction with time exponent m at least the CIR index.

**Conclusion.** The squared boundary weight has weighted integral bounded by a common constant times r to the power min(1/2,ν/2).

**Formal proof.** Use the Laplace transform of the actual factor and compare ordinary and size-biased conditional masses to a larger lower tail.

**Scope.** The constant depends on the CIR parameters, horizon and time power.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.boundary_budget`
after `import LSV.Calibration.CIR.DynamicBoundary`. [Lean source](../LSV/Calibration/CIR/DynamicBoundary.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Compact Galerkin spans of the physical zero-marginal CIR graph

`dfm.finance.cir-physical-centered-galerkin-spans` · Level B · Certified

**Hypotheses.** The CIR gamma shape exceeds one and the rate is positive. Either stationary energy weight is allowed at any real price-band center.

**Conclusion.** There exist increasing finite-dimensional spans of compact smooth jets centered under the original gamma law. Their union is dense in the closed physical zero-marginal graph.

**Formal proof.** Average the state in the original gamma law and extend the lift using the explicit gamma inverse moment. Identify the kernel via tensor multiplication and injectivity of the state coordinate. Project a countable dense core onto this kernel.

**Scope.** This result identifies the spatial approximation spaces. The uniform time-dependent Gårding estimate still needs the full flux budgets.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCenteredEnergyGraph_galerkin_spans`
after `import DufetelleMath.MathematicalFinance.CIRCenteredEnergyGraph`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCenteredEnergyGraph.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Compatibility of the physical CIR solves across price centers and initial horizons

`dfm.finance.cir-physical-inverse-center-and-time-restrictions` · Level B · Certified

**Hypotheses.** Matching physical flux and coefficient representatives with the corrected price localization score. The complete or local spatial evolution is injective at the target center.

**Conclusion.** The complete light solve and the heavy local solve with the corresponding light-state rank source agree across centers. The local inverse and both physical loads are compatible with restriction to an initial interval.

**Formal proof.** Transport the equations via the exact weighted test identities and apply uniqueness. On an initial interval the time restriction of the form and source is the corresponding local representative.

**Scope.** The causal inverse statement concerns the local form. The change-of-center statements take matching representatives as hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.cirFullLightPhysicalSolve_changeCenter`
after `import DufetelleMath.MathematicalFinance.CIRLightPhysicalSolveCenter`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLightPhysicalSolveCenter.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Compatible light and heavy CIR evolutions along one physical price path

`dfm.finance.cir-matched-stationary-two-weight-price-path` · Level B · Certified

**Hypotheses.** Fixed stationary gamma parameters, one physical price coefficient path, a square-integrable heavy flux, inverse maps for the full light and local heavy equations, and injectivity of the local light equation.

**Conclusion.** The complete light solve and the heavy local solve with the projected rank correction give the same Bochner state after restriction. Both solve bounds use their corresponding physical loads.

**Formal proof.** Lift each price coefficient to the two weights. The exact local form and load identities on divided tests transfer the heavy evolution to the light equation, where injectivity identifies the restricted state.

**Scope.** The hypothesis supplies the diagonal inverses and the local light injectivity.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirStationaryCoupledPathSolve`
after `import DufetelleMath.MathematicalFinance.CIRStationaryCoupledPathSolve`. [Lean source](../DufetelleMath/MathematicalFinance/CIRStationaryCoupledPathSolve.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Compatible order-zero physical solutions at the compensated Gaussian CIR reference

`dfm.finance.cir-compensated-order-zero-compatible-solutions` · Level B · Certified

**Hypotheses.** Compatible light and heavy order-zero flux families, equality under the heavy-to-light restriction, and the two physical diagonal inverses.

**Conclusion.** At every integer center the paired state satisfies its two physical equations, and both state families transport coherently across centers.

**Formal proof.** Solve both physical equations with the paired inverse. Center transport follows from injectivity and the equality of each physical flux representative.

**Scope.** The statement concerns order-zero solutions when the two weights agree on the source.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCompensatedGaussianOrderZeroSolutions`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianOrderZeroSolutions`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianOrderZeroSolutions.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Compatible stationary CIR paired solve with a common norm bound

`dfm.finance.cir-stationary-paired-solve-budget` · Level B · Certified

**Hypotheses.** Common stationary price paths, the diagonal inverse budgets, and injectivity of the unprojected light operator.

**Conclusion.** The physical flux solve is bounded and its heavy solution restricts to the full light solution.

**Formal proof.** The coefficient lifts have a common supremum budget. The light solve feeds the projected rank correction and the heavy local solve through bounded maps.

**Scope.** The estimate controls the order-zero map from the weighted Bochner flux space.

Lean declaration `DufetelleMath.MathematicalFinance.cirStationaryPhysicalPairedSolve_compatible_and_bounded`
after `import DufetelleMath.MathematicalFinance.CIRStationaryMatchedPairedBudget`. [Lean source](../DufetelleMath/MathematicalFinance/CIRStationaryMatchedPairedBudget.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Compatible weak Leibniz products in two weighted families of price bands

`dfm.finance.cir-two-weight-weak-product` · Level B · Certified

**Hypotheses.** Order s ≥ 1, scalar band bounds and weak tests through s + 1, compatible square-time Hilbert fibre jets through s + 1 and s, a uniform time bound through light order two and a bounded map identifying the undifferentiated heavy and light fibres.

**Conclusion.** There exist weighted weak product jets through s + 1 and s with explicit bounds independent of the center and the time measure. At all common orders their representatives agree after the change of fibre, simultaneously at all integer centers for almost every time.

**Formal proof.** Use the Sobolev graph on each unit interval to obtain the strong low coordinates. Apply mixed estimates, reconstruct the smooth weighted sections by a summable envelope and identify the Leibniz sums by weak tests. Uniqueness of derivatives propagates order-zero compatibility to every common order.

**Scope.** This is a product theorem for specified inputs. The identification of these inputs for a physical pair, flux assembly and the nonlinear branch are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.hasCIRTwoWeightFibreProduct_of_jets`
after `import DufetelleMath.MathematicalFinance.CIRTwoWeightFibreProduct`. [Lean source](../DufetelleMath/MathematicalFinance/CIRTwoWeightFibreProduct.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Compensated CIR Gaussian price reference and spot expectation

`dfm.finance.cir-compensated-price-gaussian-law` · Level B · Certified

**Hypotheses.** The stationary price profile has tail parameter b > 1, and the Gaussian shift has nonnegative variance v and mean v/2.

**Conclusion.** The convolved price density stays positive, has mass one, and has the same finite spot expectation as the stationary price.

**Formal proof.** Tonelli and translation invariance give unit mass and the exact moment product. The Gaussian moment generating function at minus one gives the factor one.

**Scope.** This statement gives the marginal law at each variance and the preserved exponential moment.

Lean declaration `DufetelleMath.MathematicalFinance.cirGaussianCompensatedPriceDensity_law`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedPriceGaussianLaw`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedPriceGaussianLaw.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Compensated endpoint cost on a price strip

`dfm.calibration.cir-vertical-loss` · Level B · Certified

**Hypotheses.** The limiting conditional density has unweighted vertical root energy on every positive time strip.

**Conclusion.** On each compact price strip away from the initial date the qM-weighted squared error of the compensated inverse root mean is little-o of the cutoff radius.

**Formal proof.** Slice the weak derivative, identify the probability profile on almost every fibre and apply the localized score bound with dominated convergence.

**Scope.** This controls the endpoint cost in (8.1). The price slope requires horizontal energy.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.Energy.loss_limit`
after `import LSV.Calibration.CIR.VerticalLoss`. [Lean source](../LSV/Calibration/CIR/VerticalLoss.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Compensated physical test coefficient and transport between price bands

`dfm.finance.cir-compensated-operator-price-score-center-transport` · Level B · Certified

**Hypotheses.** Nonnegative physical variance, a tail parameter at least one, and time in the prescribed closed horizon.

**Conclusion.** The test coefficient added to the price gradient equals the weight score minus the density score. The coefficients in two bands differ by the two weight scores.

**Formal proof.** The smoothed density has a positive pointwise formula and a logarithmic derivative. The density score cancels when comparing the coefficients between centers.

**Scope.** The identity is pointwise and concerns the test coefficient of the compensated Gaussian reference.

Lean declaration `DufetelleMath.MathematicalFinance.cirGaussianCompensatedOperatorPriceScorePath_changeCenter`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalCoefficientIdentities`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalCoefficientIdentities.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Complete light CIR inverse at the compensated Gaussian reference

`dfm.finance.cir-compensated-gaussian-full-light-inverse` · Level B · Certified

**Hypotheses.** Gamma shape above one, positive rate and volatility parameter, tail parameter at least one, and strictly positive variance below a common cap.

**Conclusion.** The complete light evolution operator for the compensated Gaussian reference is invertible, including its price marginal, on all price centers and horizons.

**Formal proof.** The compensated paths satisfy centered light Gårding and the common lifted coefficient envelope. The physical scalar and centered inverse theorem applies to these paths.

**Scope.** The statement concerns the order-zero light evolution with zero initial trace.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCompensatedGaussianFullLightInverse`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianFullLightInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianFullLightInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Complete two-weight data space for normalized CIR fluxes

`dfm.finance.cir-reinforced-two-weight-flux-space` · Level B · Certified · Definition

**Hypotheses.** The CIR shape is greater than one and the gamma rate is positive. Both horizontal and vertical normalized currents carry weak price jets, with one additional order at the light weight.

**Conclusion.** The physical flux jets common to both weights form a complete normed space. Its norm is the maximum of the two uniform localization norms.

**Formal proof.** At each weight, compatibility across centers and consecutive weak-derivative relations are closed linear conditions. The heavy-to-light contraction supplies a closed compatibility condition on the common derivatives.

**Scope.** The space retains the two normalized currents as data, and does not identify all pairs yielding the same divergence.

Lean declaration `DufetelleMath.MathematicalFinance.completeSpace_cirTwoWeightFluxPriceSpace`
after `import DufetelleMath.MathematicalFinance.CIRTwoWeightFluxPriceSpace`. [Lean source](../DufetelleMath/MathematicalFinance/CIRTwoWeightFluxPriceSpace.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Concentration of the CIR Young measure at one conditional law and its first moment

`dfm.calibration.cir-young-concentration` · Level B · Certified

**Hypotheses.** A Young limit of the truncated CIR calibration sequence with integrable initial factor.

**Conclusion.** For almost every price-time pair the Young kernel is a Dirac mass. Its law is the barycentre, its mean is the conditional first moment and its size-biased law is identified.

**Formal proof.** Localize the centered scalar equation, apply the even Green kernel identity and determine the covariance on rational rectangles. Apply the countable rigidity criterion.

**Scope.** The point is specific to the chosen subsequence. Concentration alone does not give a density of the joint law.

Lean declaration `LSV.Calibration.CIR.FirstMoment.Young.concentration`
after `import LSV.Calibration.CIR.CenteredConcentration`. [Lean source](../LSV/Calibration/CIR/CenteredConcentration.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Conditional Gibbs normalization with a vanishing weight

`dfm.calibration.cir-partition` · Level B · Certified

**Hypotheses.** Positive shape and temperature, continuous tilted potential bounded above by a constant minus y. For the vanishing weight a positive fractional power dominates the boundary increment up to a linear error.

**Conclusion.** There is a unique admissible log partition. For y/(1+y) it lies strictly above the boundary threshold.

**Formal proof.** Use a power lower bound on the boundary exponential, Fatou, strict decrease, continuity and domination. For unit weight evaluate the partition directly.

**Scope.** This is a fixed conditional section at positive temperature.

Lean declaration `LSV.Calibration.CIR.Slice.root`
after `import LSV.Calibration.CIR.Partition`. [Lean source](../LSV/Calibration/CIR/Partition.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Conditional forward variance on the calibrated one-factor Bergomi law

`dfm.calibration.bergomi-forward` · Level B · Certified

**Hypotheses.** Any V5 solution for the one-factor Bergomi data, initially zero factor and two ordered dates on the horizon.

**Conclusion.** The conditional expectation of the input variance at maturity given the completed natural filtration at the earlier date has the exponential forward curve formula in Section 2.5.3.

**Formal proof.** Test the backward exponential modes with a proper discounted potential and signed multiples of the mode. Concave truncation and Fatou give both sides of the martingale identity on past events.

**Scope.** The input curve refers to unleveraged variance. This is a fixed pair of dates statement.

Lean declaration `LSV.Calibration.V5.Bergomi.forward_curve`
after `import LSV.Calibration.V5.BergomiForward`. [Lean source](../LSV/Calibration/V5/BergomiForward.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Conditional strong calibration from the dynamic inverse-moment criterion

`dfm.calibration.cir-dynamic-strong` · Level B · Certified

**Hypotheses.** Spatially Lipschitz correlation, finite initial price and factor second moment, nonnegative initial factor and p greater than two. Condition (M) is tested on the selected regularizations.

**Conclusion.** For every sufficiently large time power the selected family satisfying (M) has bounded energy and admits a calibrated limiting weak solution with a strong realization of the same law for every admissible convention.

**Formal proof.** Absorb the signed term, extract the joint density, pass the generator and both root energies to the limit, then apply superposition and comparison to the physical curve.

**Scope.** This is a sufficient criterion. No unconditional inverse-moment estimate or nonlinear uniqueness is assumed to follow.

Lean declaration `LSV.Calibration.CIR.Regularization.theorem_four`
after `import LSV.Calibration.CIR.TheoremFour`. [Lean source](../LSV/Calibration/CIR/TheoremFour.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Conditional variance calibration in a centered CIR density

`dfm.finance.cir-centered-conditional-calibration` · Level B · Certified

**Hypotheses.** The relative CIR state is measurable and square-integrable under the price law times the gamma law. It is centered in the gamma fibres and yields a nonnegative density. The price target is measurable and integrable.

**Conclusion.** The physical variance quotient has the prescribed conditional expectation given price. Its absolute integral equals the absolute integral of the price target.

**Formal proof.** The conditional factor moment equals the positive gamma-weighted numerator because every centered conditional density has mass one. Its normalization cancels inside the fibre integral, yielding both absolute integrability and the calibration equation.

**Scope.** The theorem applies to each centered nonnegative density in the physical law.

Lean declaration `DufetelleMath.MathematicalFinance.cirCenteredRelativeDensity_calibrates_integrableVariance`
after `import DufetelleMath.MathematicalFinance.CIRCenteredLawIntegrableCalibration`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCenteredLawIntegrableCalibration.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Consecutive smooth conditional masses (10.4)

`dfm.calibration.cir-dynamic-compensation` · Level B · Certified

**Hypotheses.** A quadratic construction on the closed half-line with strictly positive CIR index.

**Conclusion.** For consecutive dyadic radii, the absolute mass difference is bounded both by a constant times the square root of r(1+I) times the conditional boundary mass under that root, and by a constant times the product of the larger-scale truncated mass and the boundary mass.

**Formal proof.** An explicit primitive cancels the leading power. Integrate the vertical flux by parts with vanishing endpoint errors, then use Cauchy–Schwarz and comparability.

**Scope.** The initial multiplier y/(1+y) uses boundary mass one. No uniform inverse moment is assumed.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.estimate_four`
after `import LSV.Calibration.CIR.DynamicProfiles`. [Lean source](../LSV/Calibration/CIR/DynamicProfiles.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Continuous law on the compensated CIR market branch

`dfm.finance.cir-compensated-path-branch` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one, positive variance below the compensated cap, finite jet index n ≥ 2.

**Conclusion.** One market radius works on all positive initial subintervals. Each market on the open ball carries the signed variational adjoint and a positive evolution on the light pivot. It composes across dates and obeys the actual mass and generator identities between any two dates. The scalar fields are the analytic increments of the calibrated state. A law on continuous paths realizes all the selected transitions, starts at the given product law and satisfies the integrated generator identities after each finite history.

**Formal proof.** Match the spatial and temporal scores of the compensated density with the light form and the reaction. Use the regular Gaussian reference, the uniform covariance bound and the evaluation and derivative bounds on the observed scalar jets. Apply continuous realization to the interval operators.

**Scope.** Boundary nonattainment, uniqueness in law and equality of signed marked prices with path expectations are separate questions.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_pathBranch`
after `import DufetelleMath.MathematicalFinance.CIRPathBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPathBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Continuous law on the stationary CIR market branch

`dfm.finance.cir-stationary-path-branch` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one and positive variance below the stationary cap. Order s ≥ 4, pointwise time continuity of correlation, strict uniform bound below one in absolute value and bounded price derivatives through order s+3.

**Conclusion.** One market ball and one positive duration work on all shorter initial intervals. Each market in the open ball carries the signed variational adjoint and the consistent positive evolution on the light pivot. The continuous price and factor law realizes the selected transitions with the fields of the calibrated branch, including the generator identities after every finite observation history.

**Formal proof.** Use the stationary density ratio with zero time derivative and the covariance slices from the pointwise reference. The uniform bounds of the scalar representatives and of the covariance give the hypotheses for continuous realization.

**Scope.** The duration and market radius may depend on the order. The variance cap remains unchanged. Boundary nonattainment, uniqueness in law and identification of marked prices on path space are separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_pathBranch`
after `import DufetelleMath.MathematicalFinance.CIRPathBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPathBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Continuous path law for the positive CIR pricing evolution

`dfm.finance.cir-continuous-path-law` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate, regular product reference, CIR pricing evolution and uniformly bounded spatially continuous price and covariance coefficients.

**Conclusion.** A probability on continuous price and factor paths starts from the given product law. Its coordinate law has the selected Markov transitions, dominated marginals, positive history densities and the integrated generator identities on every finite observation event.

**Formal proof.** A continuous square density controls the fourth moment of the factor. Test on centered fourth powers of smooth coordinate cutoffs. The interval estimate is uniform in the cutoff and Fatou gives the physical increment bound. Apply the dyadic continuous modification theorem to each coordinate and use finite-dimensional distributions to identify the product law.

**Scope.** Identification with the unique law of the frozen diffusion still requires the boundary and uniqueness arguments.

Lean declaration `DufetelleMath.MathematicalFinance.IsCIRPricingEvolution.continuousPathLaw`
after `import DufetelleMath.MathematicalFinance.CIRContinuousPhysicalLaw`. [Lean source](../DufetelleMath/MathematicalFinance/CIRContinuousPhysicalLaw.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Continuous stationary CIR moment trace on a unit price band

`dfm.finance.cir-continuous-factor-moment-band` · Level B · Certified

**Hypotheses.** The original-gamma profile is square-integrable. The physical zero-trace evolution has a strong price translation derivative in its time graph.

**Conclusion.** The observed stationary moment is continuous in time in the supremum norm on a unit price band. It has zero initial value and a bound uniform in band location.

**Formal proof.** The physical moment and its derivative have weakly related continuous price-pivot traces. The weighted Sobolev band operator acts on the pair of traces, preserving time continuity.

**Scope.** The result uses the original stationary gamma observation and requires the first strong graph derivative.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirContinuousFactorMomentBand`
after `import DufetelleMath.MathematicalFinance.CIRContinuousFactorMomentBand`. [Lean source](../DufetelleMath/MathematicalFinance/CIRContinuousFactorMomentBand.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Continuous-pivot agreement of the two stationary CIR weights

`dfm.finance.cir-two-weight-continuous-pivot-agreement` · Level B · Certified

**Hypotheses.** The light and heavy states lie in the zero-trace time graphs of the stationary gamma weights. The heavy Bochner energy state restricts to the light one.

**Conclusion.** Restriction of the heavy continuous pivot and its energy class gives the light continuous pivot and its energy class.

**Formal proof.** The weight restriction commutes with the spatial pivot embeddings. Both restricted paths represent the same weak energy state and have zero initial trace, so the continuous representatives agree.

**Scope.** The state equality is supplied by the two-weight evolution comparison or by another identification on the graph.

Lean declaration `DufetelleMath.MathematicalFinance.cirTimeEnergy_restrictHeavy_eq_of_zeroTraceState`
after `import DufetelleMath.MathematicalFinance.CIRTimeEnergyWeightAgreement`. [Lean source](../DufetelleMath/MathematicalFinance/CIRTimeEnergyWeightAgreement.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Contractive correction of continuous basket fluxes

`dfm.finance.continuous-basket-flux-correction` · Level B · Certified

**Hypotheses.** The basket moments are uniformly bounded below on the control ball. The reference flux is close enough to the target and the moment and base flux responses have the stated Lipschitz budgets.

**Conclusion.** The unique correction in the closed ball matches each target flux. Its distance from a trial control is bounded by the trial flux residual divided by the moment lower bound times the contractivity gap.

**Formal proof.** Divide the target minus the reference contribution by the basket moment. The quotient preserves the ball and is a contraction for the supremum norm on finite families of continuous curves.

**Scope.** The stochastic law supplying the reference contribution and basket moment must satisfy the stated uniform budgets.

Lean declaration `DufetelleMath.MathematicalFinance.existsUnique_basketFluxCorrection`
after `import DufetelleMath.MathematicalFinance.BasketFluxPicard`. [Lean source](../DufetelleMath/MathematicalFinance/BasketFluxPicard.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Contractive linear initial-interval extension of CIR flux families

`dfm.lsv.uniform-flux-family-extension-map` · Level B · Certified

**Hypotheses.** A compatible normalized CIR flux family at either weight and an extension to a longer initial time interval.

**Conclusion.** At any band the linear extension equals the usual Bochner extension by zero and its global operator norm is at most one.

**Formal proof.** Bochner extension commutes with the bounded spatial change of center. Apply the uniformly bounded compatible-family map with budget one.

**Scope.** The extension is stated for the underlying family of physical flux pairs.

Lean declaration `DufetelleMath.MathematicalFinance.cirUniformFluxDataFamily_initialIntervalExtensionMap_apply`
after `import DufetelleMath.MathematicalFinance.CIRUniformFluxInitialIntervalExtension`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformFluxInitialIntervalExtension.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Contractive time extension of physical weak flux price jets

`dfm.lsv.uniform-flux-price-jet-extension` · Level B · Certified · Definition

**Hypotheses.** A finite weak normalized flux price jet at a stationary factor weight and an extension to a longer initial horizon.

**Conclusion.** The extended jet has a nonincreasing norm and each of its coordinates is the Bochner zero extension at that order and center.

**Formal proof.** The extension of the uniformly local family commutes with the bounded value and weak derivative tests, so it induces the coefficientwise map of weak finite jets.

**Scope.** The bound holds at either stationary factor weight.

Lean declaration `DufetelleMath.MathematicalFinance.norm_cirUniformFluxPriceSpace_initialIntervalExtensionMap_apply_le`
after `import DufetelleMath.MathematicalFinance.CIRUniformFluxPriceInitialIntervalMap`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformFluxPriceInitialIntervalMap.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Control of the lower boundary layer on positive time strips

`dfm.calibration.cir-low-mass` · Level B · Certified

**Hypotheses.** Either sequence of finite-rank laws, a positive strip start and a positive radius.

**Conclusion.** Integrated conditional mass below r is bounded uniformly in rank by the strip constant times r raised to a positive exponent.

**Formal proof.** Control a negative moment directly by the weighted Lyapunov cost or through the unweighted Fisher information, then integrate the sectional bound.

**Scope.** The strip constant depends on the distance from the initial date.

Lean declaration `LSV.Calibration.CIR.Sequence.lowMass_strip`
after `import LSV.Calibration.CIR.LowMass`. [Lean source](../LSV/Calibration/CIR/LowMass.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Convergence in measure of the conditional CIR law and mean

`dfm.calibration.cir-young-measure-convergence` · Level B · Certified

**Hypotheses.** A Young limit of the truncated sequence and an integrable initial factor.

**Conclusion.** The pairs of conditional laws and means converge in measure for the common price occupation measure to a Borel representative of the point of concentration.

**Formal proof.** Test the distance truncated at one against each value of a simple function approximating the limit and use the triangle inequality.

**Scope.** The selected subsequence and a compatible metric on the Polish space of pairs are used.

Lean declaration `LSV.Calibration.CIR.FirstMoment.Young.in_measure`
after `import LSV.Calibration.CIR.YoungConvergence`. [Lean source](../LSV/Calibration/CIR/YoungConvergence.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Corrected moments for a finite CIR family with either entropy

`dfm.calibration.cir-projection` · Level B · Certified

**Hypotheses.** Positive temperature and penalty, arbitrary prescribed price probability, a finite family of smooth compact ambient tests and an admissible potential.

**Conclusion.** The corrected moment vector yields the unique dual maximizer with a quadratic gap.

**Formal proof.** Integrate the supporting inequality for the conditional Gibbs optimizer. Invert the monotone moment map after adding the penalty.

**Scope.** This determination is at a prescribed moment vector and time.

Lean declaration `LSV.Calibration.CIR.Stage.maximum`
after `import LSV.Calibration.CIR.Projection`. [Lean source](../LSV/Calibration/CIR/Projection.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Correlated principal coercivity for the moving CIR gamma pivot

`dfm.finance.cir-moving-principal-coercivity` · Level B · Certified

**Hypotheses.** The reference shape exceeds one, the tilt is in the prescribed quarter-rate range, the correlation has a uniform absolute bound, and the horizontal test has mean zero under the original gamma law.

**Conclusion.** The correlated principal quadratic form controls the horizontal and vertical energies in the moving pivot, with the correlation margin and the explicit horizontal likelihood-ratio loss.

**Formal proof.** Express the mixed term as the product of the two principal gradients. Apply the pointwise quadratic bound and the horizontal comparison between original and tilted centering.

**Scope.** The theorem applies to the principal coupled block. The physical inverse also uses lower-order current bounds and the closed spatial domain.

Lean declaration `DufetelleMath.MathematicalFinance.gammaTilt_principal_coercivity`
after `import DufetelleMath.MathematicalFinance.CIRMovingGammaEnergy`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMovingGammaEnergy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Covariance divergence exchange on the closed light CIR energy graph

`dfm.finance.cir-mixed-graph-exchange` · Level B · Certified

**Hypotheses.** Shape ν > 1 and positive rate. The covariance difference has a C¹ price representative c. With continuous price score q, the bounded classes represent c, its corrected derivative c′ + c q, and the localized score w′/w − q.

**Conclusion.** The difference of the two local forms at the specified covariances is the continuous vertical form with coefficients c and c′ + c q, on all light energy states and tests. The other coefficients are unchanged.

**Formal proof.** Apply symmetry of mixed derivatives to the weighted current on interior tests. A second integration by parts transports the localized test correction in the factor direction. The gamma current identity gives the horizontal flux, Hardy bounds the vertical flux, and density gives equality of the continuous bilinear forms.

**Scope.** The result is a spatial identity at the light weight. The time-dependent equation for the complete density requires the rank correction and the initial trace.

Lean declaration `DufetelleMath.MathematicalFinance.cirLocalSpatialForm_sub_eq_mixedVerticalForm`
after `import DufetelleMath.MathematicalFinance.CIRMixedGraphExchange`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMixedGraphExchange.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Density determination of the closed CIR spatial energy graph

`dfm.finance.cir-closed-weighted-energy-graph` · Level B · Certified

**Hypotheses.** The CIR gamma shape exceeds one and the rate is positive. The energy measure has the smooth band and one of the two specified gamma pivot weights.

**Conclusion.** Projection of the closed physical jet onto its density component is injective. Both gradient components have the corresponding interior weak derivative identities.

**Formal proof.** Extend interior test pairings from smooth compact jets by continuity. Remove the positive weights locally and apply uniqueness of distributions represented by locally integrable functions.

**Scope.** The graph is spatial. Uniform coercivity for the full differential equation and matching the time trace require further estimates.

Lean declaration `DufetelleMath.MathematicalFinance.cirClosedEnergyGraph_state_injective`
after `import DufetelleMath.MathematicalFinance.CIRWeightedEnergyGraph`. [Lean source](../DufetelleMath/MathematicalFinance/CIRWeightedEnergyGraph.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Differentiated reset mark superposition and Cauchy price remainder

`dfm.lsv.threshold-reset-put-mark-sensitivity` · Level B · Certified

**Hypotheses.** Measurable holomorphic mark prices on a common disk and an integrable exponential envelope for all marks on that disk.

**Conclusion.** The derivative of the integrated price is the integral of the derivatives. The linear remainder has the Cauchy bound on the half disk with the integrated envelope.

**Formal proof.** Cauchy bounds the derivative of each mark by the integrable envelope divided by the radius. Measurable slopes give derivative measurability and the dominated superposition theorem gives the remainder.

**Scope.** The common complex disk and envelope for the mark prices are hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.thresholdResetPutMarkPrices_hasDerivAt_and_remainder`
after `import DufetelleMath.MathematicalFinance.ThresholdResetPutMarkSensitivity`. [Lean source](../DufetelleMath/MathematicalFinance/ThresholdResetPutMarkSensitivity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Directional Hessian of the CIR log partition

`dfm.calibration.cir-partition-hessian` · Level B · Certified

**Hypotheses.** Finite ambient test family, positive temperature, either weight, arbitrary dual vector and direction.

**Conclusion.** The directional second derivative is the expected squared centered test divided inside the expectation by the temperature times the weight.

**Formal proof.** Differentiate both the unnormalized density and its normalizer. The two centered linear terms vanish upon integration.

**Scope.** The Hessian can vanish on redundant directions. Strict dual optimality uses the quadratic penalty.

Lean declaration `LSV.Calibration.CIR.Stage.psi_hessian`
after `import LSV.Calibration.CIR.Hessian`. [Lean source](../LSV/Calibration/CIR/Hessian.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Discounted first-moment test for upper exits of perturbed CIR factors

`dfm.finance.perturbed-cir-upper-exit-test` · Level B · Certified

**Hypotheses.** Nonnegative stopped states, a finite time horizon, an affine upper drift bound, and a uniform expectation bound for the discounted linear test.

**Conclusion.** The test has nonpositive time-plus-generator drift. Its uniform stopped expectation implies vanishing probability of an event forcing the stopped states above levels tending to infinity.

**Formal proof.** Undo the discount by its bounded horizon factor and apply the first-moment Markov inequality on the exit event.

**Scope.** The stochastic expectation bound at the stated stopping times is an input.

Lean declaration `DufetelleMath.MathematicalFinance.cirBoundary_no_upper_exit_of_discounted_tests`
after `import DufetelleMath.MathematicalFinance.PerturbedCIRUpperBoundary`. [Lean source](../DufetelleMath/MathematicalFinance/PerturbedCIRUpperBoundary.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Distributional identification of a centered CIR time-graph derivative

`dfm.finance.cir-centered-strong-price-derivative-weak-tests` · Level B · Certified

**Hypotheses.** The centered zero-trace time graph has a strong derivative under price translation at zero displacement.

**Conclusion.** The derivative state represents the weak spatial price derivative against every compact interior test as an identity of Bochner time classes.

**Formal proof.** The graph difference quotients converge strongly and project continuously to tested value coordinates. The spatial-test limit lifted to the Bochner space is the distributional pairing. Uniqueness of the strong limit identifies both expressions.

**Scope.** The result uses the stationary CIR weights and requires the strong translation derivative in the full centered time graph.

Lean declaration `DufetelleMath.MathematicalFinance.cirCenteredZeroTracePriceDerivative_weakTests`
after `import DufetelleMath.MathematicalFinance.CIRTimeGraphShiftWeakDerivative`. [Lean source](../DufetelleMath/MathematicalFinance/CIRTimeGraphShiftWeakDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Divergent price pairing for a single Hölder target at bounded spatial energy

`dfm.calibration.cir-holder-divergence` · Level B · Certified

**Hypotheses.** A CIR index ν strictly between zero and one and an exponent 0 ≤ s < (1−ν)/2.

**Conclusion.** One target has no locally finite measure as the time derivative of its price density. A sequence of auxiliary joint densities has bounded spatial energies, entropy and positive moments while the price pairing diverges for every nonnegative time power.

**Formal proof.** Choose the frequency and the amplitude together, estimate the resulting price flux and use the explicit conditional barycentre.

**Scope.** The auxiliary laws are not required to satisfy the joint evolution equation. This is not a nonexistence result.

Lean declaration `LSV.Calibration.CIR.Wave.proposition_six`
after `import LSV.Calibration.CIR.HolderObstruction`. [Lean source](../LSV/Calibration/CIR/HolderObstruction.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Dyadic regularity of the price flux under Theorem 2(ii)

`dfm.calibration.cir-holder-criterion` · Level B · Certified

**Hypotheses.** The spatial derivative of the scalar variance is uniformly s-Hölder for almost every date, 1/2 < s < 1. The integer m satisfies 2 < m and 1/2 + 1/m < s.

**Conclusion.** The actual price flux has an approximation satisfying (6.3) with exponent p = m and an integrable common time budget.

**Formal proof.** Test differences and scaled derivatives of a smooth compact kernel. Convexity controls the dyadic tails. Identify the limit in L1 and sum the weighted error and derivative budgets on disjoint time bands.

**Scope.** The construction only specifies spatial derivatives across the separate time bands. It requires no differentiability in time.

Lean declaration `LSV.Calibration.CIR.Morrey.approximation`
after `import LSV.Calibration.CIR.HolderCriterion`. [Lean source](../LSV/Calibration/CIR/HolderCriterion.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Dyadic score bounds for a Lipschitz local variance

`dfm.calibration.lipschitz-score` · Level B · Certified

**Hypotheses.** Bounded, uniformly elliptic local variance, Borel in time and Lipschitz in space. Positive horizon and finite real exponent at least one.

**Conclusion.** Uniform dyadic score bounds and integrable powers on almost every slice, with the weak derivative identified. The constant precedes the choice of the marginal curve.

**Formal proof.** Apply interior gradient bounds to spatial mollifications. Compensate Gaussian tails on a moving cover and pass through mixtures and Fatou.

**Scope.** The score identity holds for almost every positive time.

Lean declaration `LSV.Calibration.V5.Elliptic.scores`
after `import LSV.Calibration.V5.ScalarBands`. [Lean source](../LSV/Calibration/V5/ScalarBands.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Energy and locality criterion with all three perturbation currents

`dfm.finance.cir-perturbed-evolution-criterion` · Level B · Certified

**Hypotheses.** In one light band the reference local form has the stated Gårding estimate. The two joint coefficient quadruples and the vertical field meet the indicated smallness bounds. The total state satisfies the homogeneous equation with these forms at the date considered.

**Conclusion.** The same form in the equation retains one quarter of the input energy margin and satisfies the negative-part identity. The associated time-graph criterion gives nonnegative total pivot traces at every date when the input margin and shift are nonnegative and the pointwise condition holds almost everywhere.

**Formal proof.** Bound each joint divergence by the uniform light load and flux constants. Apply the perturbation inequality twice and add the three locality identities. Choose the resulting forms date by date for the negative-part test.

**Scope.** Applying this criterion to the analytic branches still requires realizing the bounded classes and identifying the total equation with these exact coefficients.

Lean declaration `DufetelleMath.MathematicalFinance.hasCIRPerturbedEvolutionAt_of_currents`
after `import DufetelleMath.MathematicalFinance.CIRPerturbedEvolutionCriterion`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPerturbedEvolutionCriterion.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Energy and potential cost of corrected CIR moments

`dfm.calibration.cir-energy` · Level B · Certified

**Hypotheses.** A finite family of ambient tests, a price law, positive penalty and temperature bounded above.

**Conclusion.** The optimized value equals the weighted entropy times temperature plus expected potential and quadratic penalty. It controls half the potential plus the entire penalty up to a rank-independent constant.

**Formal proof.** Integrate the log partition identity and dominate the negative part by an integrable gamma envelope.

**Scope.** Static bound at the optimizer. Time differentiation is separate.

Lean declaration `LSV.Calibration.CIR.Stage.optimized_energy`
after `import LSV.Calibration.CIR.Energy`. [Lean source](../LSV/Calibration/CIR/Energy.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Energy lift of the centered moment in the light CIR rank current

`dfm.finance.cir-projected-rank-profile` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, a price center and an arbitrary state of finite light energy.

**Conclusion.** The continuous projected rank lift has value π(mu) − π(u), horizontal coordinate equal to the corresponding price derivative multiplied by √m, and zero factor derivative.

**Formal proof.** Lift the scalar moment of the centered state as a factor-constant function. The scalar projection and derivative commute with the constant mean lift. On this lifted profile the local horizontal flux with half covariance realizes the projected rank flux.

**Scope.** This spatial calculation does not by itself identify all time-dependent scalar traces or give positivity.

Lean declaration `DufetelleMath.MathematicalFinance.cirProjectedRankProfile_components`
after `import DufetelleMath.MathematicalFinance.CIRRankProfileLift`. [Lean source](../DufetelleMath/MathematicalFinance/CIRRankProfileLift.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Entry bound for conditional entropy with a singular initial law

`dfm.calibration.singular-initial-energy` · Level B · Certified

**Hypotheses.** Positive dates approach zero. The price variables converge almost surely to the initial price on a coupling and the prescribed vector tends to the initial test moments. The initial potential is integrable.

**Conclusion.** The dual values eventually lie below the weighted initial potential plus any strictly positive tolerance, for arbitrary dual parameters.

**Formal proof.** Spend half the penalty on the moment error and bound the partition integral on small intervals around the initial factor.

**Scope.** The rank and the positive penalty parameter are fixed when taking the limit at zero.

Lean declaration `LSV.Calibration.V5.Start.entry`
after `import LSV.Calibration.V5.InitialEnergy`. [Lean source](../LSV/Calibration/V5/InitialEnergy.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Equality of call prices across calibrated models

`dfm.calibration.calls-target` · Level B · Certified

**Hypotheses.** Two solutions with common horizon, local target and initial log-price marginal.

**Conclusion.** Expected call payoffs coincide at every maturity and strike.

**Formal proof.** Project the path laws and identify their scalar marginals by uniqueness.

**Scope.** This determines one-time price marginals only.

Lean declaration `LSV.Calibration.V5.Solution.same_calls`
after `import LSV.Calibration.V5.CallPrices`. [Lean source](../LSV/Calibration/V5/CallPrices.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Exact Jacobi calibration with two inaccessible endpoints

`dfm.calibration.jacobi` · Level B · Certified

**Hypotheses.** (H), positive reversion and diffusion constants, interior mean, nonnegative lower endpoint, absolute input correlation below one, two indices above one, integrable initial price and inverse boundary powers strictly below the respective indices minus one.

**Conclusion.** Exact weak calibration and strong realization at the selected law with both endpoints avoided and beta ceiling equal to the smaller of the two increased exponents.

**Formal proof.** Use the effective state-dependent correlation, the two inverse-power generator estimates and partial fractions of the reciprocal diffusion variance.

**Scope.** The price Brownian motion comes first in the strong realization. No uniqueness across different selected laws is claimed.

Lean declaration `LSV.Calibration.V5.Jacobi.Orders.existence`
after `import LSV.Calibration.V5.JacobiTheorem`. [Lean source](../LSV/Calibration/V5/JacobiTheorem.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Exact conjugation of the moving CIR pivot equation

`dfm.finance.cir-fixed-pivot-conjugation` · Level B · Certified

**Hypotheses.** The reference factor is in the positive gamma interior and the normalized balance holds at the point with the indicated time and spatial derivatives.

**Conclusion.** Multiplication by the half-tilt exponential gives the fixed-pivot balance with the positive factor potential at half the tilt speed and the exact vertical flux correction.

**Formal proof.** Differentiate the conjugating multiplier in time and in the factor coordinate and apply the product rule to both fluxes.

**Scope.** The pointwise balance and the two energy estimates apply on their indicated domains. The closed weak graph and the construction of the physical branch remain separate obligations.

Lean declaration `DufetelleMath.MathematicalFinance.cirMovingPivot_conjugate_normalized_equation`
after `import DufetelleMath.MathematicalFinance.CIRFixedPivotConjugation`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFixedPivotConjugation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact diagonal energy of the light stationary CIR form

`dfm.finance.cir-light-spatial-diagonal-energy` · Level B · Certified

**Hypotheses.** The stationary gamma shape exceeds one and the rate is positive. The state belongs to the light weighted closure, variance is constant, and the two affine currents have their given physical representatives.

**Conclusion.** The stationary spatial form on the diagonal is the sum of the principal energy, affine and rank-one gradient tests, price-score tests and the scalar reaction.

**Formal proof.** Identify the normalized horizontal current almost everywhere. Use the closed square-root Hardy multiplier for the price test and split the integrals by square-integrability of the corresponding pivot functions.

**Scope.** The decomposition uses the light stationary weight and zero factor-score correction.

Lean declaration `DufetelleMath.MathematicalFinance.cirLightLinearizedSpatialForm_diagonal`
after `import DufetelleMath.MathematicalFinance.CIRLightSpatialEnergy`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLightSpatialEnergy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact inverse moment threshold on the closed half-line

`dfm.calibration.cir-inverse-threshold` · Level B · Certified

**Hypotheses.** Positive CIR parameters. The nonnegative factor marginals solve the weak time-dependent generator equation. Positive date and nonnegative exponent p.

**Conclusion.** The negative moment of order p is finite exactly when p is strictly below the CIR index.

**Formal proof.** Backward exponential tests identify the transform. A two-sided Laplace estimate and Fubini with the Mellin kernel give both directions, including equality at the threshold.

**Scope.** This is a property of the marginal equation. It does not construct joint LSV paths.

Lean declaration `LSV.Calibration.CIR.FactorEquation.inverse_moment`
after `import LSV.Calibration.CIR.SmallBall`. [Lean source](../LSV/Calibration/CIR/SmallBall.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Exact marginal projection of the full light CIR time operator

`dfm.finance.cir-light-marginal-time-equation` · Level B · Certified

**Hypotheses.** The light CIR energy graph uses the stationary gamma law with shape greater than one. The bounded physical coefficients are lifted from price fields and the scalar form collects the same coefficients.

**Conclusion.** Projecting the full time equation to factor-constant tests gives the scalar time equation of the projected state.

**Formal proof.** The full physical weak form agrees with the scored scalar current and reaction when tested against the constant-factor section. The pivot mass commutes with the projection, so the two identities pass to the Bochner time graph.

**Scope.** The projected identity is linear. Applying an inverse requires Gårding budgets for the two equations and their coupling.

Lean declaration `DufetelleMath.MathematicalFinance.cirFullLightEvolution_marginal`
after `import DufetelleMath.MathematicalFinance.CIRLightEvolutionDiagonal`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLightEvolutionDiagonal.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact marked variance projection at the compensated Gaussian reference

`dfm.finance.cir-compensated-projected-perturbed-markets` · Level B · Certified

**Hypotheses.** The hypotheses of the compensated probability branch, with positive variance below the same frozen cap and integer order n at least two.

**Conclusion.** At every date of each nonempty initial interval, the realized variance including the joint perturbation is integrable. Its integrals against all bounded Borel price tests agree with the target variance under the actual price marginal. This marginal has density one plus the observed zeroth perturbation relative to the reference.

**Formal proof.** The third scalar observation supplies the joint variance correction integrated against the total density. The normalized first moment and the correction sum to the positive denominator after adding the unit term. Cancel that denominator in the price integral and disintegrate over the physical product reference.

**Scope.** The equality concerns the state laws at each date. Identifying a perturbed diffusion law requires the forward equation and a path construction.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_projectedPerturbedMarkets`
after `import DufetelleMath.MathematicalFinance.CIRProjectedPerturbedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRProjectedPerturbedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact marked variance projection at the stationary reference

`dfm.finance.cir-stationary-projected-perturbed-markets` · Level B · Certified

**Hypotheses.** The hypotheses of the stationary probability branch, including pointwise time continuity of correlation, bounded price derivatives through order s+3 and s at least four. The local variance cap is unchanged.

**Conclusion.** On each nonempty initial interval of the common positive duration, the analytic perturbed branch realizes the target variance against every bounded measurable price test under its actual marginal at each date. Its probability laws form a continuous curve with finite factor moments of every natural order.

**Formal proof.** Read all three scalar moments on the same continuous trace. Apply the marked projection identity and the continuous square density criterion to that trace.

**Scope.** The state radius is common to the initial intervals. The parameter neighborhood may depend on the interval. Path law and pricing identities remain separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_projectedPerturbedMarkets`
after `import DufetelleMath.MathematicalFinance.CIRProjectedPerturbedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRProjectedPerturbedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact two-weight flux budget for the CIR scalar marginal lift

`dfm.finance.cir-marginal-lift-flux-budget` · Level B · Certified

**Hypotheses.** The reference gamma shape exceeds one and its rate is positive. The marginal profile and price derivative are given at the point.

**Conclusion.** The normalized centered price correction has exact squared current norms under both reference gamma weights.

**Formal proof.** Split the actual lifted flux into its mean and the normalized factor minus one. Evaluate the two resulting gamma moments and scale by the squared scalar coefficient.

**Scope.** The theorem bounds the source after lifting a scalar marginal. It supplies neither the marginal solution nor the inverse of the full closed graph.

Lean declaration `DufetelleMath.MathematicalFinance.cirMarginalLift_centered_source_budget`
after `import DufetelleMath.MathematicalFinance.CIRCenteredFluxBounds`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCenteredFluxBounds.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact weak CIR calibration with a first initial factor moment, Theorem 1(i)

`dfm.calibration.cir-first-weak` · Level B · Certified

**Hypotheses.** A market satisfying (H) and (R), positive CIR parameters, an arbitrary initial law with nonnegative integrable factor and integrable exponential price.

**Conclusion.** There is a calibrated weak solution with the prescribed price marginals, joint occupation density and a true price martingale. The factor may start at zero.

**Formal proof.** Extract the Young limit from truncated initial factors, identify the joint equation and prove absolute continuity of its occupation. Identify the physical mean by disintegration and realize the resulting balanced curve on paths.

**Scope.** The stronger weighted energy bound of Theorem 1(ii) requires an additional moment. No nonlinear uniqueness is asserted.

Lean declaration `LSV.Calibration.CIR.FirstMoment.theorem_one_i`
after `import LSV.Calibration.CIR.FirstDensity`. [Lean source](../LSV/Calibration/CIR/FirstDensity.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Exact weak calibration with relative variance and a variable correlation gap

`dfm.calibration.weak-v5` · Level B · Certified

**Hypotheses.** V5 target, potential and initial integrability, directional and weighted coefficient estimates. The scale moment holds on the uniquely determined scalar curve.

**Conclusion.** One selected continuous path law satisfies the SDE, true price martingale, exact physical calibration and the full range of density estimates.

**Formal proof.** Construct the scalar score under (H), solve the penalized moment systems, pass to the joint equation and its path law and restore the physical mean.

**Scope.** Existence does not imply uniqueness of the nonlinear law.

Lean declaration `LSV.Calibration.V5.weak_existence`
after `import LSV.Calibration.V5.Theorem`. [Lean source](../LSV/Calibration/V5/Theorem.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Extension of the centered CIR evolution to the full light equation

`dfm.finance.cir-centered-evolution-full-light-extension` · Level B · Certified

**Hypotheses.** The physical light form has bounded measurable time dependence, and each coefficient representative depends only on price. The state solves the centered zero-trace equation.

**Conclusion.** Embedding the centered state and lifting its dual derivative gives the full light linearized equation with source evaluated on the centered part of each test.

**Formal proof.** Decompose each test into its centered part and its factor-constant lift. The constant part is orthogonal to the centered mass and annihilated by the physical form, so the graph map intertwines the evolution operators.

**Scope.** The test projection uses the original gamma measure and the light fixed pivot.

Lean declaration `DufetelleMath.MathematicalFinance.cirPhysicalLightCenteredEvolution_extendsToFull`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalCenteredFullEvolution`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalCenteredFullEvolution.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Factor and mixed terms of CIR entropy production

`dfm.calibration.cir-production` · Level B · Certified

**Hypotheses.** Finite rank with a polynomially controlled barrier, at any positive temperature and any price.

**Conclusion.** The entropy generator splits into its pure price average, a vertical Fisher term with explicit weight corrections, and two mixed terms for the centered score and the boundary mass.

**Formal proof.** Integrate the factor derivative twice, then the mixed derivative once, retaining the correlation outside the conditional integral.

**Scope.** The estimates for the correction and entropy terms are separate from this equality.

Lean declaration `LSV.Calibration.CIR.Stage.weighted_production`
after `import LSV.Calibration.CIR.Production`. [Lean source](../LSV/Calibration/CIR/Production.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Failure of local finite measure regularity for the time derivative of the price density

`dfm.calibration.cir-no-time-measure` · Level B · Certified

**Hypotheses.** The exponent s belongs to [0,1). The initial log price is standard normal.

**Conclusion.** There is a uniformly elliptic variance with a uniform spatial Lipschitz bound and, for positive s, a uniformly s-Hölder spatial derivative. The density of its price equation has a distributional time derivative which is not a locally finite measure.

**Formal proof.** Perturb the Gaussian by the forward spatial operator applied to a localized oscillatory potential. Test the perturbation on a fixed interior box by smooth moving waves of sup norm at most one. A positive inverse-width term dominates the uniform remainder.

**Scope.** The obstruction concerns regularity of the reference. For s above 1/2 the strong existence theorem still applies.

Lean declaration `LSV.Calibration.CIR.Wave.proposition_two`
after `import LSV.Calibration.CIR.WaveObstruction`. [Lean source](../LSV/Calibration/CIR/WaveObstruction.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Failure of three comparison criteria with both marginal laws prescribed

`dfm.calibration.cir-two-marginals` · Level B · Certified

**Hypotheses.** The CIR index lies in (0,1]. The local variance is one, correlation zero and the stationary gamma rate one.

**Conclusion.** An explicit joint density has the Gaussian price and stationary gamma factor marginals, bounded conditional mean above and away from zero, all marginal powers of order greater than minus the index, finite entropy and weighted root energy. Conditions (C), (8.5) and (8.1) all fail.

**Formal proof.** Center a localized price oscillation under its Gaussian law and couple it with a narrower gamma law. Integrate the two physical root costs. A sine test on contracting rectangles gives a uniform positive lower bound for the approximation cost.

**Scope.** A smooth compact test detects a jump in the joint moments even up to time null sets. The auxiliary family therefore does not solve the joint equation.

Lean declaration `LSV.Calibration.CIR.Coupling.proposition_four`
after `import LSV.Calibration.CIR.CouplingTheorem`. [Lean source](../LSV/Calibration/CIR/CouplingTheorem.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Faithful bounded evaluation of the uniform CIR scalar price jets

`dfm.finance.cir-uniform-scalar-bounded-evaluation` · Level B · Certified

**Hypotheses.** A nonnegative horizon and a uniform scalar price jet of order at least two.

**Conclusion.** Evaluation of the common continuous scalar trace is bounded and linear at each date and price. All pointwise evaluations together determine the uniform jet.

**Formal proof.** Uniqueness of continuous representatives preserves addition. The uniform representative bound gives continuous linear evaluation over the reals, and compatibility of the weak derivatives makes it injective.

**Scope.** The statement concerns evaluation of the uniform scalar state and its traces.

Lean declaration `DufetelleMath.MathematicalFinance.scalarPriceEval_injective`
after `import DufetelleMath.MathematicalFinance.CIRUniformScalarBoundedEvaluation`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformScalarBoundedEvaluation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### First-order normalized source terms from two-weight CIR products

`dfm.finance.cir-first-order-product-source` · Level B · Certified

**Hypotheses.** Compatible Hilbert-valued product jets of light order n + 2 and heavy order n + 1, a bounded factor observation and measurable coefficients b and c with uniformly bounded classical price jets through n + 1.

**Conclusion.** The source b ∂x + c applied to the product has compatible section jets through n + 1 and n. Their budgets are explicit and use only the derivatives of the coefficients through the output order. At each center the values agree almost everywhere with the first two Leibniz coordinates in the indicated expression.

**Formal proof.** Truncate and differentiate both weak jets. Apply mixed Bochner multiplication with the binomial bounds. Check order-zero agreement and recover the other orders by uniqueness of the weak derivatives. Add the two normalized components of the expression.

**Scope.** The coefficients are inputs to this estimate. Substitution of the price and covariance coefficients and the nonlinear fixed point require further arguments.

Lean declaration `DufetelleMath.MathematicalFinance.HasCIRTwoWeightFibreProduct.exists_source`
after `import DufetelleMath.MathematicalFinance.CIRFirstOrderProductSource`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFirstOrderProductSource.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Fixed-law CIR comparison by approximation, Lemma 5

`dfm.calibration.cir-comparison` · Level B · Certified

**Hypotheses.** A calibrated weak solution of the construction and absolutely continuous coefficient approximants on each positive-time strip with finite error U and squared slope V, U(1+V) tending to zero.

**Conclusion.** Copies on the same input coincide, and one Borel solution map realizes this path law on every prescribed basis.

**Formal proof.** Price each endpoint error against qM. Bound the central error by integrating moving windows, apply stopped Ito with compactly supported curvature and then decode the diagonal coupling.

**Scope.** The criterion is specific to the fixed path law. It does not assert uniqueness among different calibrated laws.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.comparison`
after `import LSV.Calibration.CIR.Criterion`. [Lean source](../LSV/Calibration/CIR/Criterion.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Fixed-pivot inverse on the full physical CIR graph

`dfm.finance.cir-full-fixed-pivot-inverse` · Level B · Certified

**Hypotheses.** The gamma shape exceeds one. A continuous bounded time family satisfies a uniform Gårding estimate in the full weighted CIR graph.

**Conclusion.** The physical zero-trace time operator has a bounded inverse on the square-integrable dual sources at either stationary weight.

**Formal proof.** Pull back the Hilbert mass through the injective physical density coordinate. Apply fixed-pivot Galerkin inversion on the separable full spatial graph.

**Scope.** The result uses a fixed pivot and a supplied Gårding estimate.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirFullEvolutionEquiv_of_garding`
after `import DufetelleMath.MathematicalFinance.CIRUncenteredTimeInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUncenteredTimeInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Fixed-pivot inverse on the physical centered CIR graph

`dfm.finance.cir-centered-fixed-pivot-inverse` · Level B · Certified

**Hypotheses.** The gamma shape exceeds one and the rate is positive. The continuous centered family of forms is bounded and satisfies a uniform Gårding estimate.

**Conclusion.** The centered zero-trace evolution operator has a bounded inverse on the square-integrable dual sources. The estimate controls the physical state and the weak dual time derivative.

**Formal proof.** The positive pivot form is induced by the injective physical density coordinate. Apply Galerkin existence and uniqueness in the actual separable centered state space.

**Scope.** The inverse assumes the uniform estimate for the supplied family and uses a fixed pivot.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCenteredEvolutionEquiv`
after `import DufetelleMath.MathematicalFinance.CIRCenteredTimeInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCenteredTimeInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Forward equation for a physical trace of the normalized light evolution

`dfm.finance.cir-light-generator-forward` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν > 1, positive rate. A moving reference ratio with its time derivative, the graph unit, a zero-trace evolution satisfying the normalized variational equation almost everywhere, and the corresponding nonnegative physical measure trace.

**Conclusion.** For every smooth compactly supported test on the whole plane the physical generator integral is integrable in time and its integral up to any date equals the change of the test expectation since time zero.

**Formal proof.** Pair the equation with the moving lift. The time derivative of the reference cancels the reaction term of the adjoint. Use the continuous pivot trace to identify both endpoints, and change measure almost everywhere in time for the generator.

**Scope.** The statement assumes a normalized evolution. Instantiation for each market branch and realization on path space are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.cirGeneratorEquation_forward`
after `import DufetelleMath.MathematicalFinance.CIRGeneratorForward`. [Lean source](../DufetelleMath/MathematicalFinance/CIRGeneratorForward.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### From the signed light flux decomposition to the frozen equation for the total state

`dfm.finance.cir-signed-light-equation` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, a light energy state and its full variational equation. The raw pair is the negative sum of a reference defect pair, a coefficient increment on the total state and the projected rank pair. The two covariance profiles are C¹ with the stated corrected derivatives and the localized test score represents the difference of the two logarithmic scores.

**Conclusion.** The time derivative plus the frozen local form evaluated on the reference state plus the perturbation equals zero in the full spatial dual.

**Formal proof.** Identify the three dual loads by the covariance exchange, the projected rank lift and the center identity. Use the full-form identity on arbitrary states and cancel the signed terms in the spatial dual.

**Scope.** Application to the nonlinear branch needs the pointwise realization of its flux components, followed by the uniform smallness estimate for the frozen coefficients.

Lean declaration `DufetelleMath.MathematicalFinance.cirFrozenLightEquation_of_signed_pairs`
after `import DufetelleMath.MathematicalFinance.CIRFrozenLightEquation`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFrozenLightEquation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Full light CIR inverse from its physical price blocks

`dfm.finance.cir-full-light-price-path-inverse` · Level B · Certified

**Hypotheses.** Continuous bounded price coefficient paths and invertibility of the induced scalar and centered zero-trace evolution operators.

**Conclusion.** The complete physical light evolution operator, including the scalar marginal, is invertible.

**Formal proof.** Establish the exact scalar projection and centered section identities for the lifted spatial coefficient classes. Apply the triangular inverse to the associated split time graphs.

**Scope.** The two diagonal inverses are hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.isInvertible_cirFullLightEvolution_of_pricePathBlocks`
after `import DufetelleMath.MathematicalFinance.CIRLightInverseFromPricePathBlocks`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLightInverseFromPricePathBlocks.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Full light stationary CIR inverse on the physical price path

`dfm.finance.cir-full-light-physical-garding-inverse` · Level B · Certified

**Hypotheses.** Stationary gamma shape above one, positive rate, continuous bounded physical price coefficient paths with positive principal coefficient and bounded lower orders, and a uniform centered Gårding inequality on the light closed energy graph.

**Conclusion.** The complete stationary light evolution at zero trace is continuously invertible on the stated price paths.

**Formal proof.** Collect the scalar coefficients and obtain its Gårding inverse. Apply the centered Gårding inverse using the literal zero vertical coefficient. Combine the two inverses by the exact triangular splitting.

**Scope.** The statement concerns the light weight. The physical coefficient envelopes and centered Gårding inequality are assumed.

Lean declaration `DufetelleMath.MathematicalFinance.isInvertible_cirFullLightEvolution_of_priceEnvelope`
after `import DufetelleMath.MathematicalFinance.CIRLightPhysicalGardingInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLightPhysicalGardingInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Gaussian factor marginal in the one-factor Bergomi model

`dfm.calibration.bergomi-gaussian` · Level B · Certified

**Hypotheses.** A V5 solution for the one-factor Bergomi data with initial factor zero.

**Conclusion.** Every factor marginal is centered Gaussian with variance (1-exp(-2κt))/(2κ), including the degenerate law at zero.

**Formal proof.** Compute all exponential moments by the martingale identity and use uniqueness of the complex moment generating function.

**Scope.** A marginal law at every date does not specify the joint distribution at multiple dates.

Lean declaration `LSV.Calibration.V5.Bergomi.gaussian`
after `import LSV.Calibration.V5.BergomiGaussian`. [Lean source](../LSV/Calibration/V5/BergomiGaussian.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Global corrected moment evolution for CIR on the closed half-line

`dfm.calibration.cir-global-moments` · Level B · Certified

**Hypotheses.** Positive CIR parameters, elliptic spatially Lipschitz target, bounded Borel correlation strictly inside the unit interval and a law supported on the closed half-plane with integrable potential.

**Conclusion.** One scalar law supplies the corrected moment equations for every finite family of smooth compact tests. Solutions exist on the full horizon and their optimized energy has upper limit at most the initial expected potential.

**Formal proof.** Use compact support to bound the conditional generator, solve the bounded evolution and localize the partition on positive subintervals approaching the initial factor.

**Scope.** The generator bound depends on the test family. Existence of a joint calibrated path law requires passing to the limit.

Lean declaration `LSV.Calibration.CIR.finite_rank_global`
after `import LSV.Calibration.CIR.Global`. [Lean source](../LSV/Calibration/CIR/Global.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Global corrected moment systems under the scalar score estimate

`dfm.calibration.global-moment-evolution` · Level B · Certified

**Hypotheses.** V5 data, a coupled scalar price process satisfying the weak scalar equation, the price score and its time-integrable source as specified by ScoreData.

**Conclusion.** For every sufficiently large Lyapunov coefficient, all finite ranks and all positive penalties admit global solutions. A common bound controls the potential, penalty, confinement and weighted dissipation up to every positive date.

**Formal proof.** Derive the time increment by an envelope argument. Apply the discounted energy inequality with an integrable source, pass to zero using the upper entry bound and exclude the first hitting time of the cutoff.

**Scope.** This is a finite-dimensional result. The passage to a joint calibrated path law under these hypotheses is separate.

Lean declaration `LSV.Calibration.V5.finite_rank_global`
after `import LSV.Calibration.V5.Global`. [Lean source](../LSV/Calibration/V5/Global.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Global finite-rank construction with a bounded second price derivative

`dfm.calibration.global-smooth-scalar` · Level B · Certified

**Hypotheses.** V5 data and initial law, with bounded first and second weak spatial derivatives of the target as specified by SecondDerivative.

**Conclusion.** One scalar process and a common coefficient threshold suffice for all finite systems, including the uniform bounds up to the final date.

**Formal proof.** Construct the scalar process, derive the integrable source from dyadic score bounds and use global continuation for the original V5 factor data.

**Scope.** The scalar regularity assumption excludes a target with a corner. No uniform correlation gap or quadratic growth of the potential is imposed.

Lean declaration `LSV.Calibration.V5.finite_rank_global_smooth`
after `import LSV.Calibration.V5.ScoredCoupling`. [Lean source](../LSV/Calibration/V5/ScoredCoupling.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Gårding inequality for the light physical stationary CIR form

`dfm.finance.cir-light-stationary-physical-garding` · Level B · Certified

**Hypotheses.** The stationary gamma shape exceeds one, correlation is uniformly below one in absolute value, and the actual affine, covariance, price-score and reaction coefficients satisfy the given uniform envelopes.

**Conclusion.** The true light form controls the horizontal and vertical gradient energies up to mass and first-factor-moment terms. Below the explicit variance threshold it satisfies a uniform Gårding estimate on the closed centered graph.

**Formal proof.** Split the exact physical diagonal form. Apply the principal margin, transport cancellation and the affine, rank-one, score and reaction estimates. Absorb the remaining first factor moment by the gamma Hardy inequality.

**Scope.** The result is for the light stationary weight. The time family and heavier regularity require separate estimates.

Lean declaration `DufetelleMath.MathematicalFinance.cirStationaryLightPhysical_garding`
after `import DufetelleMath.MathematicalFinance.CIRStationaryPhysicalGarding`. [Lean source](../DufetelleMath/MathematicalFinance/CIRStationaryPhysicalGarding.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Gårding inverse for the centered physical CIR form class

`dfm.finance.cir-centered-physical-class-garding-inverse` · Level B · Certified

**Hypotheses.** The six physical coefficient fields are continuous in time with values in the spatial essential supremum space. The full spatial form satisfies a Gårding inequality on states with zero original gamma marginal.

**Conclusion.** The zero-trace operator of the unshifted centered form class has a bounded inverse with the continuous-family Gårding estimate.

**Formal proof.** The time coefficient classes have the prescribed continuous representatives almost everywhere. Restricting the unshifted physical form to the centered graph identifies its class with the representative of the continuous Gårding evolution.

**Scope.** The result uses the stationary CIR pivot and assumes the stated physical Gårding inequality.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCenteredPhysicalClassEquiv_of_continuousCoefficients`
after `import DufetelleMath.MathematicalFinance.CIRCenteredClassInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCenteredClassInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Half-line integration by parts for CIR conditional densities

`dfm.calibration.cir-vertical-parts` · Level B · Certified

**Hypotheses.** A finite-rank reconstruction and a twice differentiable potential with polynomial bounds. A differentiable scalar test and its derivative grow polynomially in the admissible radius.

**Conclusion.** The average of (ν + yg)f + yf′ is zero, where g is the actual vertical derivative of the logarithmic density relative to the CIR speed power.

**Formal proof.** Obtain polynomial envelopes for the Gibbs density. Differentiate yu and take compact interval endpoints along sequences where the primitive tends to zero.

**Scope.** The growth radius allows inverse powers at zero only for the weighted scheme.

Lean declaration `LSV.Calibration.CIR.Stage.vertical_parts`
after `import LSV.Calibration.CIR.VerticalParts`. [Lean source](../LSV/Calibration/CIR/VerticalParts.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Heavy CIR rank-flux jets from the light centered time graph

`dfm.finance.cir-heavy-rank-flux-jet-budget` · Level B · Certified

**Hypotheses.** The three heavy coefficient translation paths and the light centered time-graph orbit have bounded derivatives through the stated order.

**Conclusion.** The normalized heavy rank-flux orbit has the same price regularity budget, with the explicit rank-flux constant and the Leibniz factor.

**Formal proof.** The light physical Bochner state is a contractive observation of the centered time graph and commutes with price translations. The bounded heavy rank-flux coefficient map then supplies the bilinear jet estimate.

**Scope.** The estimate controls the rank-one forcing using the light solution orbit and the supplied coefficient budgets.

Lean declaration `DufetelleMath.MathematicalFinance.norm_iteratedDeriv_cirBochnerHeavyRankFluxOrbit_of_centeredGraph_le`
after `import DufetelleMath.MathematicalFinance.CIRHeavyRankOrbitFromGraph`. [Lean source](../DufetelleMath/MathematicalFinance/CIRHeavyRankOrbitFromGraph.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Heavy CIR rank-one forcing from the light energy state

`dfm.finance.cir-light-to-heavy-rank-forcing` · Level B · Certified

**Hypotheses.** The stationary gamma shape exceeds one, the rate is positive, and the three rank-one current coefficients are essentially bounded at the heavy weight.

**Conclusion.** The heavy horizontal rank-one current is controlled by the light state and its light price gradient with explicit gamma moment constants.

**Formal proof.** Use the original gamma state and gradient moment maps. Compute the two tensor norms under the heavy gamma weight. Bound the three products by their coefficient norms.

**Scope.** The result supplies the rank-one source of the heavy local equation.

Lean declaration `DufetelleMath.MathematicalFinance.cirLightToHeavyRankForcing_norm_le`
after `import DufetelleMath.MathematicalFinance.CIRLightHeavyRankForcing`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLightHeavyRankForcing.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Higher price regularity of the local CIR evolution

`dfm.finance.cir-local-physical-evolution-orbit-regularity` · Level B · Certified

**Hypotheses.** The translated physical coefficient and normalized flux paths have finite order smoothness in their respective Bochner spaces. The local base operator is invertible, and the zero-trace state solves the base equation.

**Conclusion.** The state orbit under price translation has the same smoothness in the full zero-trace time graph at either stationary weight.

**Formal proof.** Translate the local current and the test by the physical adjoint identity. The bounded form class and the flux load have smooth parameter dependence. Inverting the translated graph equation at the origin and applying the translation law gives smoothness along the orbit.

**Scope.** The result assumes the invertible local base operator and the stated data smoothness.

Lean declaration `DufetelleMath.MathematicalFinance.contDiff_cirLocalPhysicalEvolutionOrbit`
after `import DufetelleMath.MathematicalFinance.CIRLocalTranslatedEvolutionRegularity`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLocalTranslatedEvolutionRegularity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Holomorphic integration of threshold reset put mark prices

`dfm.lsv.threshold-reset-put-mark-holomorphy` · Level B · Certified

**Hypotheses.** Measurable layer prices that are holomorphic along a complex market line with a common square-root polynomial times decaying exponential envelope.

**Conclusion.** The layer-integrated price remains holomorphic on the same complex disk.

**Formal proof.** A decaying exponential bounds the square-root polynomial envelope on the negative tail. The envelope is integrable on the remaining compact interval, so holomorphic integration under domination applies.

**Scope.** The envelope is supplied as a bound on the layer prices.

Lean declaration `DufetelleMath.MathematicalFinance.analyticOnNhd_integral_thresholdResetPutMarkPrices`
after `import DufetelleMath.MathematicalFinance.ThresholdResetPutHolomorphicMarks`. [Lean source](../DufetelleMath/MathematicalFinance/ThresholdResetPutHolomorphicMarks.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Homogeneous chain rule for arbitrary finite families of CIR masses

`dfm.calibration.cir-homogeneous-chain` · Level B · Certified

**Hypotheses.** Quadratic construction at a fixed smoothing index, finite integral of J²/S₁ under the weighted price law, any finite list of dyadic scales, and a C² function homogeneous of degree one on the positive orthant.

**Conclusion.** The distributional balance (53) holds for the composite density. The flux contracts the original fluxes with the partial derivatives. The source also subtracts their spatial derivatives paired with the fluxes.

**Formal proof.** Use Euler’s identity and invariance under positive rescaling, apply the weak balance to ratios, then remove the reference coordinate. Quadratic confinement and factor dissipation control the reciprocal coarse mass.

**Scope.** Local identity on interior test cylinders. No derivative at the vertex of the cone is required.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.lemma_four`
after `import LSV.Calibration.CIR.HomogeneousChain`. [Lean source](../LSV/Calibration/CIR/HomogeneousChain.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Homogeneous chain rule for the truncated masses (Lemma 6)

`dfm.calibration.cir-chain-rule` · Level B · Certified

**Hypotheses.** Two integrable mass equations tested by spatial mollifiers on an interior time slab. The denominator is positive almost everywhere. The ratio has continuous sections, compact positive range and a weighted energy increment bound. Both fluxes have finite local inverse-weight square cost.

**Conclusion.** The distributional identity (10.7) holds for each smooth function of the logarithmic ratio, with the spatial derivative acting on the products of test and coefficients.

**Formal proof.** The homogeneous lift is Lipschitz even at the cone vertex. Commute a spatial convolution onto the test. Uniform weighted square bounds give weak convergence of its slopes by interval testing, followed by dominated convergence in time.

**Scope.** The mass equations and the bounds entering the chain rule must be verified for the particular choice of cutoff. No derivative of the denominator is required.

Lean declaration `LSV.Calibration.CIR.Chain.lemma_six`
after `import LSV.Calibration.CIR.ChainLog`. [Lean source](../LSV/Calibration/CIR/ChainLog.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Horizon-uniform scalar and state-dependent fluxes at the compensated Gaussian reference

`dfm.finance.cir-gaussian-reference-sources` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, b ≥ 1, nonnegative variance level, n ≥ 2 and locally finite energy measures. The price reference is the Gaussian evolution with its compensating covariance.

**Conclusion.** One pair of score and covariance budgets works for every nonnegative reference horizon and initial interval. For every pair of uniform scalar inputs, both the pure and state-dependent first-order fluxes belong to the domain of the reinforced inverse and satisfy explicit bounds.

**Formal proof.** Identify the iterated price derivatives of the Gaussian log score and compensating covariance. Obtain uniform bounds before fixing time, then apply the two-weight estimates for scalar and state-dependent expressions with the same coefficient budgets.

**Scope.** This source estimate alone does not establish cancellation of the center defect, the nonlinear branch or positivity of a law.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_referenceSources`
after `import DufetelleMath.MathematicalFinance.CIRReferenceSources`. [Lean source](../DufetelleMath/MathematicalFinance/CIRReferenceSources.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Individual quoted puts from a compact smile Jacobian

`dfm.finance.compact-smile-quoted-put-grid` · Level B · Certified

**Hypotheses.** Compact twice differentiable spot payoffs with continuous second derivatives lie in prescribed strike zones. Their vector scores are integrable and their scored Jacobian is invertible. Each nonempty quoted grid covers its zone at the given mesh radius.

**Conclusion.** If the spectral mesh error times the norm of the inverse Jacobian is below one, one put per zone can be selected with a full-rank scored sensitivity matrix.

**Formal proof.** Replicate each payoff by its second-derivative put strip and interchange the score and strike integrals. Round inside each zone using measurable finite cells, apply the spectral perturbation bound, and extract an individual strike per row by determinant multilinearity.

**Scope.** The theorem is conditional on the specified scored compact-payoff Jacobian and a common score bound.

Lean declaration `DufetelleMath.MathematicalFinance.exists_individualPuts_of_compactSmileJacobian`
after `import DufetelleMath.MathematicalFinance.CompactSmileQuoteGrid`. [Lean source](../DufetelleMath/MathematicalFinance/CompactSmileQuoteGrid.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Initial interval restriction of the paired physical CIR equations

`dfm.finance.cir-physical-flux-solves-initial-interval` · Level B · Certified

**Hypotheses.** Matching coefficient and flux representatives on the initial interval and injective short light evolution. The heavy companion uses matching local forms and light states.

**Conclusion.** Restriction of the long light and ranked heavy states gives the short-interval solution.

**Formal proof.** Restrict the bounded forms and physical loads. The rank term depends only on the restricted light state. Injectivity identifies each graph solution.

**Scope.** The elementary restriction result covers the physical equations at order zero.

Lean declaration `DufetelleMath.MathematicalFinance.cirFullLightPhysicalSolve_initialInterval`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalPairedSolveInitialInterval`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalPairedSolveInitialInterval.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Initial-interval agreement of compensated Gaussian physical coefficients

`dfm.lsv.causal-compensated-gaussian-coefficients` · Level B · Certified

**Hypotheses.** An admissible stationary gamma reference and two nested initial horizons.

**Conclusion.** The six physical coefficient classes at either weight coincide almost everywhere on the shorter horizon.

**Formal proof.** Their continuous price paths depend only on the common time value. The stationary vertical correction is constant, and the factor-constant Bochner lift preserves time restriction.

**Scope.** The statement concerns coefficient paths on the compensated Gaussian reference.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussianPhysicalCoefficients_ae_initialIntervalRestriction`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalInitialIntervalPaths`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalInitialIntervalPaths.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Integrable moments of the scaled scalar price flux

`dfm.calibration.cir-price-flux` · Level B · Certified

**Hypotheses.** A bounded elliptic spatially Lipschitz target, its scalar price equation and a compatible price density.

**Conclusion.** For every real p at least one, moments of the scaled score and scaled price flux of order p are integrable over time.

**Formal proof.** Use the V5 dyadic score estimates, the weak product rule and the essential bound on the derivative of the target.

**Scope.** No second spatial derivative of the target is needed. This is a first-order estimate.

Lean declaration `LSV.Calibration.CIR.Score.moments`
after `import LSV.Calibration.CIR.Score`. [Lean source](../LSV/Calibration/CIR/Score.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Integrated entropy dissipation with a variable correlation gap

`dfm.calibration.variable-gap-dissipation` · Level B · Certified

**Hypotheses.** V5 data, a scalar price density admitting a weak logarithmic derivative on the date in question and a finite scalar source integral.

**Conclusion.** A single threshold for the Lyapunov coefficient yields the price-integrated dissipation estimate at almost every date for all ranks, parameters and smooth compact test families.

**Formal proof.** Compute the derivative of the variance-weighted projection, eliminate the compact price correction and integrate the two vertical derivatives with vanishing traces. Absorb the scalar source at the conjugate exponent.

**Scope.** The rate identity along evolving moments is proved separately in Band.evolution.

Lean declaration `LSV.Calibration.V5.Bounds.integrated_dissipation`
after `import LSV.Calibration.V5.IntegratedRate`. [Lean source](../LSV/Calibration/V5/IntegratedRate.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Interior current of the compensated Gaussian CIR product

`dfm.finance.cir-compensated-gaussian-product-current` · Level B · Certified

**Hypotheses.** Positive constant variance and time, tail parameter at least one, and an interior factor value of a gamma law with positive shape and rate.

**Conclusion.** The Gaussian product reference satisfies the scalar time derivative equal to the sum of the horizontal and crossed flux derivatives.

**Formal proof.** Gaussian integration by parts differentiates the average in its standard deviation. The price heat equation gives the constant-variance current, and differentiating the gamma primitive supplies the missing mixed term.

**Scope.** The identity holds at positive time and at interior factor values.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussianProduct_fluxBalance`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianProductCurrent`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianProductCurrent.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Interior gradient estimate at every finite exponent

`dfm.calibration.interior-gradient` · Level B · Certified

**Hypotheses.** A spatially regularized one-dimensional divergence equation with time-measurable diffusion, uniform ellipticity, spatial Lipschitz control, bounded solution and bounded forcing in divergence form.

**Conclusion.** The integral of the p-th power of the spatial derivative on the interior cylinder is bounded by a constant times the p-th power of the joint height for every finite real p at least one.

**Formal proof.** Apply the quadratic BMO estimate and a dyadic excess argument with recentering on children of large quadratic cost.

**Scope.** This is a local unweighted estimate. Its use for a score requires compensation of small density values.

Lean declaration `LSV.Calibration.V5.Parabolic.interior_gradient`
after `import LSV.Calibration.V5.InteriorGradient`. [Lean source](../LSV/Calibration/V5/InteriorGradient.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Interior martingale law on the compensated CIR market branch

`dfm.finance.cir-compensated-interior-branch` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one, positive variance below the compensated cap, finite jet index n ≥ 2.

**Conclusion.** The same continuous probability law used for signed path prices and their adjoint has a strictly positive factor simultaneously at all dates. Every smooth compact planar generator test yields a continuous martingale in the natural filtration. The generator uses the calibrated increments of the analytic physical state.

**Formal proof.** A compact logarithmic barrier has vanishing upper drift after normalization. Remove the price cutoff, bound stopped expectations on finite grids and use a countable dense set and continuity. For the martingale identity use Fubini under each restricted history, then extend the finite cylinder identities to the natural filtration.

**Scope.** The full horizon is allowed. Uniqueness of the frozen law and its identification with the calibrated forward marginals require separate arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_interiorBranch`
after `import DufetelleMath.MathematicalFinance.CIRInteriorBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRInteriorBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Interior martingale law on the stationary CIR market branch

`dfm.finance.cir-stationary-interior-branch` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one and positive variance below the stationary cap. Order s ≥ 4, pointwise time continuity of correlation, strict uniform bound below one in absolute value and bounded price derivatives through order s+3.

**Conclusion.** The same continuous probability law used for signed path prices and their adjoint has a strictly positive factor simultaneously at all dates. Every smooth compact planar generator test yields a continuous martingale in the natural filtration. The generator uses the calibrated increments of the analytic physical state.

**Formal proof.** A compact logarithmic barrier has vanishing upper drift after normalization. Remove the price cutoff, bound stopped expectations on finite grids and use a countable dense set and continuity. For the martingale identity use Fubini under each restricted history, then extend the finite cylinder identities to the natural filtration.

**Scope.** The duration and market radius may depend on the order. The variance cap remains unchanged. Uniqueness of the frozen law and its identification with the calibrated forward marginals require separate arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_interiorBranch`
after `import DufetelleMath.MathematicalFinance.CIRInteriorBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRInteriorBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Interior spatial Hölder control of the scalar price law

`dfm.calibration.cir-price-modulus` · Level B · Certified

**Hypotheses.** The scalar price equation has a uniformly elliptic coefficient, Borel in time and Lipschitz in space. Its continuous spatial density is bounded by B on a larger rectangle.

**Conclusion.** At relative distance e at most 1/8 the density changes by at most C B e^s for any fixed 1/2 ≤ s < 1.

**Formal proof.** Use the rectangle identity and interior gradient integrability for the regularized conservation equation. Iterate an oscillation estimate at the top time and pass to the price density.

**Scope.** The rectangle must stay at positive times. No time continuity of the spatial derivative is asserted.

Lean declaration `LSV.Calibration.CIR.Morrey.local_modulus`
after `import LSV.Calibration.CIR.MorreyPrice`. [Lean source](../LSV/Calibration/CIR/MorreyPrice.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Joint analytic expansion of the two physical CIR fluxes in the paired source norm

`dfm.finance.cir-physical-flux-expansion` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate and horizon, locally finite energy measures, order s = n + 1 ≥ 2 and the pure and product source bounds of HasCIRReferenceSources. The latter are established for the stationary and compensated Gaussian references at the manuscript orders.

**Conclusion.** Bounded linear maps P, Q realize the two physical moments. A bounded linear map S and a bounded bilinear map B realize the pure and product flux jets at both weights. With f = (R, √R) and J the passage to the original scalar norm, the map S(J f) + B(J f)u is analytic at the origin. Its differential is S(J df) + B(J(1,1))u. The remainder has quadratic and two-point difference bounds in the paired flux norm on a common ball.

**Formal proof.** Recover linearity and bilinearity from the heavy order-zero observations, the linearity of the scalar and energy fibres and uniqueness of the compatible flux jets. Combine the two moment maps and source operators with the analytic profile pair, and apply the two-point Taylor estimate in an isometric completion.

**Scope.** The expansion is local at positive horizon. Uniform radii for a family of shrinking horizons, the fixed point, and the probabilistic identification require further work.

Lean declaration `DufetelleMath.MathematicalFinance.HasCIRReferenceSources.physicalFluxExpansion`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalFluxExpansion`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalFluxExpansion.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Joint analytic price and covariance multipliers of the market and physical CIR state

`dfm.finance.cir-physical-moment-expansion` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate and horizon, locally finite energy measures and s = n + 1 ≥ 2. Market inputs belong to the uniform scalar time algebra and states to the compatible two-weight physical energy jet.

**Conclusion.** Two bounded linear projections give πu and π(mu) through all price coordinates up to s. The quotient (1 + h)(1 + πu)/(1 + π(mu)) and its positive square root are analytic near zero, with linear parts h + πu − π(mu) and half of it. One ball supports the pointwise identities, positivity and both quadratic and two-point remainder bounds. Each perturbed relative moment lies in [1/2, 3/2] under the explicit common norm condition.

**Formal proof.** Use the profiles 1 and m with their exact gamma moments. Compose the three-variable scalar expansion with the market projection and the two physical moment operators. Track the rescaling between the uniform scalar norm and the algebra norm in the pullback estimates.

**Scope.** The expansion concerns the scalar multipliers. Analyticity of the full physical source, a nonlinear fixed point and positivity of a probability law require separate arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirPairedEnergyJet_relativeExpansion`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalMomentExpansion`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalMomentExpansion.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Joint and marginal forward equations for the compensated market branch

`dfm.finance.cir-compensated-market-forward` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, volatility of volatility and horizon, b > 1, positive reference variance below the compensated local cutoff, fixed compensating correlation, order n ≥ 2. Market inputs are small in the continuous time path space with W^{n+3,∞} price regularity.

**Conclusion.** On every positive initial interval of the prescribed horizon the analytic solution gives a physical probability curve satisfying the joint forward equation against all compact smooth tests on the plane. The same scalar profiles calibrate its variance. The actual log-price marginal solves the scalar forward equation with volatility squared a₀(1+h) at every date.

**Formal proof.** Match the reaction to the time derivative of the moving price ratio. The signed flux identity gives the frozen coefficients of the joint generator. Remove a smooth factor cutoff using the uniform first absolute moment, then apply the variance projection to the log-price test.

**Scope.** The probability curve solves weak forward equations. Realization and uniqueness on path space and marked observations are separate questions.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_forwardMarketBranch`
after `import DufetelleMath.MathematicalFinance.CIRForwardMarketBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRForwardMarketBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Joint and marginal forward equations for the stationary market branch

`dfm.finance.cir-stationary-market-forward` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, volatility of volatility and horizon, b > 1, s ≥ 4. The fixed correlation is continuous in time at each price, bounded by r < 1 with bounded price derivatives through s + 3. The positive base variance is below the stationary local cutoff.

**Conclusion.** On all initial intervals up to a common positive duration the locally unique analytic market branch has continuous physical probabilities. Their joint generator equation and the scalar forward equation for the projected log-price law hold at all dates, with the same calibrated profiles and target variance a₀(1+h).

**Formal proof.** Recover the order-zero light equation with zero reaction and the stationary center term. Combine the signed flux decomposition with the exact physical trace. Use compact tests on both sides of the factor boundary, then pass to price-only tests by dominated convergence and the calibrated projection.

**Scope.** Uniqueness here concerns the analytic branch of the state equation. The path law, its uniqueness and marked pricing require separate proofs.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_forwardMarketBranch`
after `import DufetelleMath.MathematicalFinance.CIRForwardMarketBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRForwardMarketBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Joint equation at every maturity for a limit of CIR regularizations

`dfm.calibration.cir-regular-balance` · Level B · Certified

**Hypotheses.** A joint narrow and strong limit of regularized constructions and a finite initial factor second moment.

**Conclusion.** The limiting joint laws obey the integrated generator equation of the original target for every smooth compact test at every maturity.

**Formal proof.** Quadratic confinement controls the first moment. Calibrated quotient convergence and the square-root product estimate yield convergence of all four fluxes.

**Scope.** The equation describes the selected joint curve. No uniqueness of nonlinear calibration is asserted.

Lean declaration `LSV.Calibration.CIR.Regularization.Family.Narrow.Joint.equation`
after `import LSV.Calibration.CIR.FamilyBalance`. [Lean source](../LSV/Calibration/CIR/FamilyBalance.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Joint expansion of the relative CIR price and covariance multipliers

`dfm.finance.cir-uniform-scalar-relative-expansion` · Level B · Certified

**Hypotheses.** A nonnegative finite horizon, integer s ≥ 2 and three inputs h, p, k in the uniform scalar jet algebra with the equivalent submultiplicative norm.

**Conclusion.** The relative coefficient R and its positive square root are analytic at zero. The first variations are h + p − k and half that expression. At each date and price R equals (1 + h)(1 + p)/(1 + k) on the open unit ball. The joint remainder is quadratic and satisfies a two-point Lipschitz bound proportional to the larger input norm on a smaller ball.

**Formal proof.** Apply the analytic relative profiles to the three coordinate projections. Evaluate by real algebra characters, identify the value at zero and use the analytic Taylor remainder difference estimate in the complete scalar space.

**Scope.** The two moment perturbations are independent scalar inputs here. The resulting estimates cover the scalar factors of the physical fluxes. The mixed products with energy states are a separate step.

Lean declaration `DufetelleMath.MathematicalFinance.cirScalarPriceTimeAlgebra_relative_expansion`
after `import DufetelleMath.MathematicalFinance.CIRScalarRelativeExpansion`. [Lean source](../DufetelleMath/MathematicalFinance/CIRScalarRelativeExpansion.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Joint extraction of conditional laws and their means with a single initial CIR moment

`dfm.calibration.cir-young-limit` · Level B · Certified

**Hypotheses.** Exact calibrations for the truncated initial states with the common reference price. The original factor is nonnegative with integrable first moment.

**Conclusion.** One subsequence converges jointly at every date and its graphs of conditional laws and means converge to a disintegrated measure over the same price occupation measure, as in (38).

**Formal proof.** Use a closed space of pairs with all truncated absolute moments bounded by the recorded mean. Its mean sublevels are compact. Apply (39), Prokhorov and disintegration, restoring the factor T after normalization.

**Scope.** This extraction alone does not identify a conditional law for the nonlinear limit. Covariance and the first moment identification require separate arguments.

Lean declaration `LSV.Calibration.CIR.FirstMoment.young_limit`
after `import LSV.Calibration.CIR.YoungLimit`. [Lean source](../LSV/Calibration/CIR/YoungLimit.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Joint multipliers on the two-weight physical flux space

`dfm.finance.cir-joint-flux-operator` · Level B · Certified

**Hypotheses.** Shape ν above one, positive rate, T ≥ 0 and locally finite physical measures. Each of the two independent joint directions is smooth inside the positive half-plane, with bounded horizontal derivatives through n+2 and pointwise time continuity of these derivatives.

**Conclusion.** Diagonal multiplication by the pair of directions, or by their first price derivatives, is bilinear continuous on the paired physical flux space of order n with norm at most 2^(n+2), independently of the horizon and centers. The value identities hold on both weights.

**Formal proof.** Project the flux onto scalar jets. Use interior test functions for the weak Leibniz rule and induct on the retained order. Agreement at order zero propagates to all shared orders. Assemble the two components and recover bilinearity from the separating heavy observations.

**Scope.** The operator acts on given normalized source jets. The physical coefficients and scalar quotient must still be inserted in the two fluxes.

Lean declaration `DufetelleMath.MathematicalFinance.cirPairedFluxJet_jointMultiplier`
after `import DufetelleMath.MathematicalFinance.CIRJointFluxOperator`. [Lean source](../DufetelleMath/MathematicalFinance/CIRJointFluxOperator.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Joint plane law and price calibration for smooth targets

`dfm.calibration.plane-smooth` · Level B · Certified

**Hypotheses.** V5 inputs with the additional bounded derivative condition SecondDerivative on the price target.

**Conclusion.** Existence of the scalar price law and a calibrated solution on the plane with that price projection at every date and constant exponential price moment.

**Formal proof.** Construct the scalar realization and the integrated score input, then apply the calibrated plane equation theorem.

**Scope.** This does not cover price targets with corners. No uniform gap or quadratic moment of the factor is imposed.

Lean declaration `LSV.Calibration.V5.equation_exists_smooth`
after `import LSV.Calibration.V5.Physical`. [Lean source](../LSV/Calibration/V5/Physical.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Joint realization of signed CIR perturbations on the weak market domain

`dfm.finance.cir-perturbed-market-branches` · Level B · Certified

**Hypotheses.** Shape above one, positive rate, locally finite physical measures, a family of normalized perturbed branches on positive initial intervals, and the coefficient budget at the chosen reference correlation bound.

**Conclusion.** Each interval admits an analytic map of the weak market and the four coefficient perturbations to the state and two scalar increments. One closed ball supports the signed observations, the marked moment, the pointwise coefficient bounds and the quadratic and Lipschitz remainder estimates. The state radius is common to the initial intervals.

**Formal proof.** Pull back by the linear market embedding. Separate the signed rank term using the original moments and evaluate the extra currents at the full scalar profiles. Restrict the joint realization to the coefficient ball.

**Scope.** The joint parameter radius can depend on the interval. Positivity of the total density, construction of the law and perturbed prices remain separate.

Lean declaration `DufetelleMath.MathematicalFinance.HasCIRInitialPerturbedBranches.weakMarket`
after `import DufetelleMath.MathematicalFinance.CIRPerturbedMarketBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPerturbedMarketBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Jointly continuous scalar density for a spatially Lipschitz target

`dfm.calibration.lipschitz-price-density` · Level B · Certified

**Hypotheses.** Borel target variance, bounded above and below by positive constants, uniformly Lipschitz in the price variable. The joint initial law satisfies the V5 initial conditions.

**Conclusion.** The constructed scalar curve has a positive jointly continuous density for positive dates with Gaussian mixture bounds, a strict lower bound on each compact strip and constant price expectation.

**Formal proof.** Identify a density by the weak Duhamel formula, then apply the formula again to control its supremum. Restart from Dirac laws and identify the parametrix. Prove continuity using a moving integrable envelope.

**Scope.** The scalar density estimate and the logarithmic derivative estimate are distinct. This theorem does not assert score bounds.

Lean declaration `LSV.Calibration.V5.Target.price_density`
after `import LSV.Calibration.V5.JointDensity`. [Lean source](../LSV/Calibration/V5/JointDensity.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Little-o error of the compensated inverse square root

`dfm.calibration.cir-integrated-error` · Level B · Certified

**Hypotheses.** Family of positive-index profiles with integrable unweighted vertical energy and measurable approximation losses.

**Conclusion.** The integrated squared error weighted by the conditional mean is little-o of the radius.

**Formal proof.** Use compensation and dominated convergence of the shrinking energy integral.

**Scope.** This is the error estimate in the comparison argument. The derivative cost requires spatial regularity as well.

Lean declaration `LSV.Calibration.CIR.Profile.integrated_error`
after `import LSV.Calibration.CIR.EdgeLimit`. [Lean source](../LSV/Calibration/CIR/EdgeLimit.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Local CIR Gårding bound under physical relative coefficient perturbations

`dfm.finance.cir-frozen-relative-multiplier-garding` · Level B · Certified

**Hypotheses.** Fixed stationary gamma parameters, either factor weight, a reference local Gårding bound and essential supremum envelopes for the base coefficients, the relative multipliers and the horizontal derivative of the price multiplier.

**Conclusion.** The relative multipliers perturb the three local physical coefficients by at most M (5 ε + 7 δ/2) in maximum essential supremum norm. The recalibrated spatial form retains half the reference Gårding margin under the explicit smallness inequality.

**Formal proof.** The product rule supplies the additional horizontal current a Rₓ/2. Bound the changes in the three physical coefficient classes and apply the operator-norm Gårding perturbation estimate.

**Scope.** The local energy estimate uses the reference Gårding bound and the stated coefficient envelopes.

Lean declaration `DufetelleMath.MathematicalFinance.cirLocalSpatialForm_garding_of_relative_coefficients`
after `import DufetelleMath.MathematicalFinance.CIRFrozenRelativeGarding`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFrozenRelativeGarding.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Local CIR Gårding estimate for the actual recalibration quotient

`dfm.finance.cir-frozen-recalibration-profile-garding` · Level B · Certified

**Hypotheses.** Fixed stationary gamma parameters, either factor weight, a reference local Gårding bound and small essential supremum envelopes for the three scalar inputs of the recalibration profile and their price derivatives.

**Conclusion.** The actual quotient and positive square root supply the required frozen coefficients and their common perturbation budget, leaving half of the reference Gårding margin under the explicit smallness inequality.

**Formal proof.** Apply the pointwise quotient and square-root bounds to the scalar inputs, combine the physical current perturbation budget and invoke the local Gårding comparison.

**Scope.** The hypothesis supplies a reference local Gårding bound and the stated input envelopes.

Lean declaration `DufetelleMath.MathematicalFinance.cirLocalSpatialForm_garding_of_recalibration_profile`
after `import DufetelleMath.MathematicalFinance.CIRFrozenCalibrationProfileGarding`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFrozenCalibrationProfileGarding.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Local Sobolev regularity of the log conditional moment

`dfm.calibration.interval-log-moment` · Level B · Certified

**Hypotheses.** The open-interval weak existence hypotheses Target, Bounds and Potential.Initial hold for one initial law. The factor coefficients and variance may depend on the full state.

**Conclusion.** One calibrated weak solution satisfies the variance projection and its log conditional moment lies locally in L^r in time with values in W^{1,r} in log price on every compact strip at positive times, for every admissible r.

**Formal proof.** Compute the derivative at finite rank with the two conditional measures, apply Jensen, remove the price density on compact strips and identify the limit through the variance-weighted marginal.

**Scope.** The estimate concerns the selected law away from time zero. It gives no endpoint exponent or global unweighted estimate.

Lean declaration `LSV.Interval.calibrated_weak_existence_log`
after `import LSV.Autonomous.Selection`. [Lean source](../LSV/Autonomous/Selection.lean)

[Related Lean applications](../docs/EXISTENCE_FORTE.md)

### Local Sobolev regularity of the normalized conditional log variance

`dfm.calibration.log-regular-v5` · Level B · Certified

**Hypotheses.** A V5 sequence with finite slice dissipation, a selected limit and a subcritical exponent.

**Conclusion.** The logarithm of the normalized conditional mean has a price derivative in the same local Lʳ space on each positive time strip.

**Formal proof.** Estimate the logarithm and the derivative using the relative cost. Pass to the limit through a weighted marginal subsequence and measurable primitives.

**Scope.** The common physical scale may be discontinuous.

Lean declaration `LSV.Calibration.V5.Sequence.Limit.log_regular`
after `import LSV.Calibration.V5.LogRegularity`. [Lean source](../LSV/Calibration/V5/LogRegularity.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Local analytic CIR calibration and marked prices at fixed correlation

`dfm.finance.cir-stationary-calibrated-diffusions` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one and positive variance below the stationary cap. Order s ≥ 4, pointwise time continuity of correlation, strict uniform bound below one in absolute value and bounded price derivatives through order s+3.

**Conclusion.** One state radius and one market radius work on every admissible initial interval. The analytic solution is locally unique in the energy fixed point formulation. The same state yields a positive weak diffusion with exact variance projection. For all finite grids the expected signed products have a continuous adjoint and a quadratic remainder on the local half-ball.

**Formal proof.** Pin the analytic state to every fixed point in the uniqueness ball. Retain the identification through marked propagation, continuous realization, the physical marginal identity and the correlated SDE reconstruction. Propagate the price differential backwards and bound the remainder on uniform complex directional discs.

**Scope.** The duration and market radius may depend on the order. The variance cap remains unchanged. Frozen uniqueness in law concerns positive weak solutions. The analytic price bounds are existential.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_calibratedDiffusions`
after `import DufetelleMath.MathematicalFinance.CIRDiffusionBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRDiffusionBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Local chart from selected individual scored puts

`dfm.finance.compact-smile-selected-put-chart` · Level B · Certified

**Hypotheses.** The nonempty bounded strike zones contain compact spot payoffs with an invertible scored Jacobian. Individual put quote vectors have continuous first derivatives and the indicated scored derivative at the reference.

**Conclusion.** There is one selected put per zone whose price vector is a differentiable local coordinate. The recalibrated payoff derivative is its parameter derivative composed with the inverse quote Jacobian.

**Formal proof.** Choose internal finite meshes at a radius that satisfies the spectral budget. Select individual puts by determinant multilinearity, then apply the inverse function theorem to their scored matrix and the chain rule to the payoff.

**Scope.** The local chart uses the specified scored derivative of the individual put prices.

Lean declaration `DufetelleMath.MathematicalFinance.exists_individualPutQuoteChart_of_compactSmileJacobian`
after `import DufetelleMath.MathematicalFinance.CompactSmileSelectedQuoteChart`. [Lean source](../DufetelleMath/MathematicalFinance/CompactSmileSelectedQuoteChart.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Local compensation via an even spatial potential

`dfm.calibration.cir-local-compensation` · Level B · Certified

**Hypotheses.** A sequence of bounded localized scalar layers with zero initial and terminal traces, a weak balance tested on every smooth spatial function, uniform bounds on the mass and the two lower-order coefficients, and convergence to zero of the smooth spatial averages almost everywhere.

**Conclusion.** The integral of the product of the mass and the second-order coefficient tends to zero on the cylinder.

**Formal proof.** Pair both slots of a smooth even potential over strictly ordered times. Symmetry and the zero terminal condition cancel the integral. Take the second derivative to an approximate identity, leaving the Green potential and its first derivative as bounded lower-order terms.

**Scope.** This gives the local compensation mechanism in (41) for the stated layers. The application to centered CIR balances is given by the ensuing concentration theorem.

Lean declaration `LSV.Calibration.CIR.Compensation.local_compensation`
after `import LSV.Calibration.CIR.CompensationCompact`. [Lean source](../LSV/Calibration/CIR/CompensationCompact.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Local evolution of corrected moments from singular initial data

`dfm.calibration.local-moment-evolution` · Level B · Certified

**Hypotheses.** V5 target, potential, directional bounds and initial measure. Each family of smooth compact tests has a positive penalty and a sufficiently large Lyapunov coefficient.

**Conclusion.** One continuous scalar process coupled to the joint initial data gives a local continuous solution of the corrected moment equation at every finite rank, with the upper entry bound for its optimal value.

**Formal proof.** Pass the scalar generator to the Euler limit. Use a uniform bound on conditional Lyapunov averages down to zero, then remove the delay in the clipped integral equation by compactness.

**Scope.** The time interval can depend on the rank. See the global continuation theorem for the additional scalar input.

Lean declaration `LSV.Calibration.V5.finite_rank_local`
after `import LSV.Calibration.V5.LocalExistence`. [Lean source](../LSV/Calibration/V5/LocalExistence.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Local physical CIR price jets from the Gårding inverse

`dfm.finance.cir-local-physical-price-jet` · Level B · Certified

**Hypotheses.** The six physical coefficient fields have continuous time representatives, a uniform local Gårding estimate and smooth price orbits. The normalized forcing admits a finite chain of square-integrable weak price derivatives.

**Conclusion.** There is a zero-trace solution of the physical local evolution whose graph-valued price orbit has the same finite regularity.

**Formal proof.** The continuous-family Gårding estimate inverts the bounded form class at zero displacement. A weak flux derivative chain gives smooth translated forcing, and the exact physical transport equation gives the graph derivative chain.

**Scope.** The result uses the local physical equation at either stationary weight and the specified coefficient and forcing classes.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirLocalPhysicalPriceJet_of_garding`
after `import DufetelleMath.MathematicalFinance.CIRLocalPhysicalPriceJetGarding`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLocalPhysicalPriceJetGarding.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Local price translations of conditional CIR densities without a second moment

`dfm.calibration.cir-price-translation` · Level B · Certified

**Hypotheses.** A weighted or plain sequence, positive initial strip date and bounded price window.

**Conclusion.** The integrated L¹ distance of conditional densities at x and x+d tends to zero as d decreases to zero, uniformly in rank.

**Formal proof.** Order the two means, estimate positive differences through size-biased roots, then truncate large means. The square of the root increment has an integrated bound quadratic in d.

**Scope.** This is a local conditional estimate. The full density also includes the scalar price law.

Lean declaration `LSV.Calibration.CIR.Sequence.price_shift_small`
after `import LSV.Calibration.CIR.StripTranslation`. [Lean source](../LSV/Calibration/CIR/StripTranslation.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Local stationary CIR Gårding inequality at both energy weights

`dfm.finance.cir-stationary-local-garding` · Level B · Certified

**Hypotheses.** The stationary gamma shape exceeds one, correlation is bounded strictly below one in absolute value, and the physical coefficients satisfy the uniform relative envelopes.

**Conclusion.** The local CIR form satisfies a Gårding estimate at both energy weights below a positive explicit variance threshold. The result holds on the full weighted energy graph.

**Formal proof.** Use the local covariance margin and affine transport cancellation. Bound the price and factor scores by derivative energy and mass, then absorb the first factor moment by the gamma Hardy bound.

**Scope.** The local form places the rank-one moment current in the source.

Lean declaration `DufetelleMath.MathematicalFinance.cirStationaryLocalPhysical_garding`
after `import DufetelleMath.MathematicalFinance.CIRLocalPhysicalGarding`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLocalPhysicalGarding.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Localization transport of the complete light CIR equation

`dfm.finance.cir-full-light-price-center-transport` · Level B · Certified

**Hypotheses.** Matching bounded physical coefficient classes at two price centers, with the horizontal test scores shifted by the difference of the localization scores.

**Conclusion.** The complete light zero-trace evolution commutes with the physical state transfer and the transpose on loads.

**Formal proof.** Original gamma moments and centering preserve their representatives. Transfer the projected rank flux, apply the exact local spatial pairing, and lift the resulting mass and form identities to the time graph.

**Scope.** The identity concerns the stationary closed CIR graphs and the specified coefficient and score agreement.

Lean declaration `DufetelleMath.MathematicalFinance.cirFullLightEvolution_changeCenter`
after `import DufetelleMath.MathematicalFinance.CIRFullLightEvolutionPriceCenters`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFullLightEvolutionPriceCenters.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Localized density estimate (10.11)

`dfm.calibration.cir-dynamic-density` · Level B · Certified

**Hypotheses.** Quadratic construction with positive CIR index. The pointwise statement allows any nonnegative inverse exponent.

**Conclusion.** The localized increment of L_r f_B(log B_r) satisfies (10.11) and vanishes outside the inverse-moment level set.

**Formal proof.** A smooth dyadic partition has common derivative bounds. Compare adjacent logarithms with the weighted mass difference, then use vertical compensation.

**Scope.** The actual inverse moment budget uses (M). The localized flux and source require separate estimates.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.estimate_eleven`
after `import LSV.Calibration.CIR.DynamicDensity`. [Lean source](../LSV/Calibration/CIR/DynamicDensity.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Logarithmic mean and time score estimate without a weight

`dfm.calibration.cir-mean-cost` · Level B · Certified

**Hypotheses.** Plain reconstruction with a polynomially controlled barrier and positive CIR parameters. The scalar multiplier is arbitrary and the absorption coefficient is positive.

**Conclusion.** The absolute product of the multiplier and log M is bounded by an arbitrary fraction of the vertical Fisher energy and explicit terms in M and the squared multiplier.

**Formal proof.** Use the exact vertical score mean and Cauchy–Schwarz to bound the inverse mean, compare squared log with M and its inverse, then complete a square.

**Scope.** Pointwise estimate before integration against the price law.

Lean declaration `LSV.Calibration.CIR.Stage.time_score_cost`
after `import LSV.Calibration.CIR.MeanCost`. [Lean source](../LSV/Calibration/CIR/MeanCost.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Logarithmic potential, singular initial law and nonuniform correlation

`dfm.calibration.logarithmic-v5` · Level B · Certified

**Hypotheses.** Any positive horizon. The coefficients and initial distribution are those of Remark 2.

**Conclusion.** Exact calibration and strong realization with the original nonsmooth price target and infinite initial second factor moment.

**Formal proof.** Localize both factors on compact subsets of the positive half-line, prove uniqueness and apply the V5 theorem.

**Scope.** The admissible Sobolev range is open at four thirds.

Lean declaration `LSV.Calibration.V5.Logarithmic.strong`
after `import LSV.Calibration.V5.ExampleStrong`. [Lean source](../LSV/Calibration/V5/ExampleStrong.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Lognormal SABR with exact calibration and strong realization

`dfm.calibration.sabr-lognormal` · Level B · Certified

**Hypotheses.** Positive volatility and volatility of volatility, constant correlation of absolute value below one, integrable initial price, both volatility moments of orders ±m for m>4 and a target satisfying (H).

**Conclusion.** The selected law is calibrated and strongly realizable. The Sobolev range is 1<r<2m/(m+4).

**Formal proof.** Use the two-power potential, the quadratic variance quotient and local comparison of the autonomous diffusion.

**Scope.** This concerns the calibrated price with unit elasticity.

Lean declaration `LSV.Calibration.V5.SABR.existence`
after `import LSV.Calibration.V5.SABRTheorem`. [Lean source](../LSV/Calibration/V5/SABRTheorem.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Marked adjoint under analytic local perturbations of the CIR action

`dfm.finance.cir-perturbed-marked-adjoint` · Level B · Certified

**Hypotheses.** A finite schedule of nonnegative lengths, analytic local reference actions at the market with a common positive energy margin and a nonnegative pivot shift. Analytic local increments admit spatial slices bounded by a common amount strictly below the margin. The initial data are analytic, the marks bounded and measurable and the terminal functional continuous linear.

**Conclusion.** The same perturbed actions have terminal operators on a common neighborhood, a backward marked adjoint and the reduced positive energy margin. At the market they preserve nonnegativity under nonnegative marks.

**Formal proof.** Add the slice representations and the identities at the negative part, then subtract the spatial perturbation bound from the energy margin. Apply the finite marked propagation theorem and its positivity criterion to the same operators.

**Scope.** A variational price criterion. Identifying the additional actions with the physical parameters on shifted intervals and constructing the associated path law are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirPerturbedMarkedAdjoint`
after `import DufetelleMath.MathematicalFinance.CIRPerturbedMarkedAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPerturbedMarkedAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Marked variational adjoints on the compensated CIR forward branch

`dfm.finance.cir-compensated-marked-forward` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν > 1, positive rate and volatility of volatility, b > 1 and positive variance below the compensated local cap. Finite jet index n ≥ 2.

**Conclusion.** The analytic increments of the calibrated forward branch give variational propagators for finite schedules with bounded signed Borel marks on each initial subinterval. For analytic initial pivot data and continuous linear terminal observations, the market response is analytic on the open ball, with a reverse derivative formula and a local quadratic remainder. Positive marks preserve positivity.

**Formal proof.** Use the common smallness tolerance of the frozen light forms for all dates. Evaluate the two analytic increments and the first price derivative in the band and apply the marked propagation theorem.

**Scope.** The conclusion concerns variational propagation in the central light band. Identification with a diffusion expectation and a quantitative complex radius are separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_markedForwardBranch`
after `import DufetelleMath.MathematicalFinance.CIRMarkedForwardBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMarkedForwardBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Marked variational adjoints on the stationary CIR forward branch

`dfm.finance.cir-stationary-marked-forward` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν > 1, positive rate and volatility of volatility, b > 1 and positive variance below the stationary local cap. Order s ≥ 4, pointwise continuous correlation in time with absolute bound strictly below one and uniformly bounded spatial derivatives through s+3.

**Conclusion.** On one common positive duration and market ball, the calibrated stationary forward branch realizes an analytic variational response for each finite schedule of bounded signed Borel marks, analytic initial pivot data and a continuous linear terminal observation. It admits the reverse derivative formula and a local quadratic remainder, with positivity for positive schedules.

**Formal proof.** Choose a common perturbation tolerance from the stationary forms and use the small-duration analytic increment family. The measurable date evaluations give the required representation of the frozen actions along the same solution.

**Scope.** The duration and radius may depend on s. The variance threshold does not. A probabilistic representation and the explicit price bound require separate proofs.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_markedForwardBranch`
after `import DufetelleMath.MathematicalFinance.CIRMarkedForwardBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMarkedForwardBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Marked variational propagators of the perturbed compensated Gaussian branch

`dfm.finance.cir-compensated-priced-perturbations` · Level B · Certified

**Hypotheses.** Positive price scale below the order-independent frozen Gaussian cap, initial exponent and gamma shape above one, positive rate, volatility and horizon, jet index n at least two.

**Conclusion.** Every positive initial interval admits a positive analytic physical branch with one common state radius. On each interval the marked adjoints on all finite schedules use the scalar functions of that same realization and the original moving potential. The reference correlation stays within one half.

**Formal proof.** Choose the common radius below both the sign and pricing tolerances. Read the bounded scalar pair from the analytic state and transfer the perturbed adjoint along the initial interval inclusion. Dirac time laws identify the score and covariance fields at every date.

**Scope.** The parameter neighborhood can depend on the initial interval. Stochastic pricing still requires identifying these propagators with the path law.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_pricedPerturbedMarkets`
after `import DufetelleMath.MathematicalFinance.CIRPricedPerturbedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPricedPerturbedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Marked variational propagators of the perturbed stationary branch

`dfm.finance.cir-stationary-priced-perturbations` · Level B · Certified

**Hypotheses.** Positive price scale below the stationary local cap, exponent and gamma shape above one, positive rate, volatility and horizon. Reference correlation strictly bounded away from unit modulus, continuous in time at each price, with bounded spatial derivatives through s+3, s at least four.

**Conclusion.** There is a positive common duration and state radius. On each shorter initial interval the marked variational adjoint of the perturbed coefficients and the positive physical state share the same two analytic scalar functions. The variance cap is unchanged.

**Formal proof.** Use the pointwise reference bounds for the restricted clocks and the light-band tolerance of the stationary form. Intersect the radius bounds before choosing the local duration. Apply the synchronized scalar projection lemma and the four-term adjoint.

**Scope.** The duration is local, with a parameter neighborhood for each interval. The identification with expected prices under a continuous law remains separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_pricedPerturbedMarkets`
after `import DufetelleMath.MathematicalFinance.CIRPricedPerturbedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPricedPerturbedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Matched gamma time profiles of the relative variance perturbation

`dfm.finance.cir-variance-marked-gamma-time-paths` · Level B · Certified

**Hypotheses.** Gamma shape above one, positive rate, a nonnegative horizon and a continuous bounded factor perturbation represented by smooth spatial profiles on the time interval.

**Conclusion.** The moment profile and its matched horizontal profile give continuous paths and bounded Bochner representatives with explicit gamma norm factors.

**Formal proof.** The bounded scalar mark multiplies the normalized factor and its square root. Bochner extension preserves each bound and the pointwise matching identity. The companion assembly transports the continuous moment traces across price bands date by date.

**Scope.** The marked profiles here depend on time and factor.

Lean declaration `DufetelleMath.MathematicalFinance.cirVarianceMarkedGammaPaths_bochner`
after `import DufetelleMath.MathematicalFinance.CIRVarianceMarkedGammaTimePaths`. [Lean source](../DufetelleMath/MathematicalFinance/CIRVarianceMarkedGammaTimePaths.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Mean instantaneous variance of the calibrated asset

`dfm.calibration.expected-instantaneous-variance` · Level B · Certified

**Hypotheses.** Any calibrated V5 solution.

**Conclusion.** At almost every date the expected calibrated variance is the integral of the target local variance against the prescribed log-price law.

**Formal proof.** Pull the variance ratio out of the conditional expectation given log price and use the exact marginal law.

**Scope.** This statement is in time almost everywhere. It imposes no identity with the unleveraged forward curve.

Lean declaration `LSV.Calibration.V5.Solution.expected_variance`
after `import LSV.Calibration.V5.MeanVariance`. [Lean source](../LSV/Calibration/V5/MeanVariance.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Mixed CIR band products with weighted scalar inputs

`dfm.finance.cir-mixed-products-weighted-scalar-input` · Level B · Certified

**Hypotheses.** Scalar data in the weighted price pivot and a continuous band observation in the complementary time norm.

**Conclusion.** Both mixed products are bounded after restricting the weighted scalar input, with the same restriction factor at every band center.

**Formal proof.** Lift the bounded price restriction to the two Bochner exponents and use the complementary mixed product estimates.

**Scope.** The estimate starts from a continuous band observation for the state factor.

Lean declaration `DufetelleMath.MathematicalFinance.norm_cirWeightedBandMixedProduct_flip_le`
after `import DufetelleMath.MathematicalFinance.CIRWeightedBandMixedProducts`. [Lean source](../DufetelleMath/MathematicalFinance/CIRWeightedBandMixedProducts.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Multiplicative factor under a spatially Lipschitz price target

`dfm.calibration.multiplicative-v5` · Level B · Certified

**Hypotheses.** Positive multiplicative factor with mean reversion, uniform correlation gap and finite direct and inverse moments of order m greater than two.

**Conclusion.** Weak calibration with Sobolev range up to 2m/(m+2) and strong realization for time-only correlation.

**Formal proof.** Transfer polynomial estimates through constant-scale normalization. Apply the V5 theorem and the multiplicative factor comparison.

**Scope.** Price-dependent correlation receives the weak conclusion.

Lean declaration `LSV.Calibration.V5.Multiplicative.existence`
after `import LSV.Calibration.V5.MultiplicativeTheorem`. [Lean source](../LSV/Calibration/V5/MultiplicativeTheorem.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Multiscale comparison for Gaussian transition kernels

`dfm.calibration.multiscale-kernel-comparison` · Level B · Certified

**Hypotheses.** A positive bounded profile evolves by a kernel with the composition identity and two Gaussian bounds on the rescaled strip. Fix an exponent strictly between zero and one.

**Conclusion.** At sufficiently small parabolic distance, one profile value is at most a constant times the other raised to the given exponent. Distance and constant are uniform over these flows.

**Formal proof.** Iterate a Gaussian envelope at decreasing radii, balancing the near and far parts of each transition integral.

**Scope.** The comparison uses the kernel bounds as input. A local divergence estimate is still needed to control the gradient.

Lean declaration `LSV.Calibration.V5.multiscale_comparison`
after `import LSV.Calibration.V5.Multiscale`. [Lean source](../LSV/Calibration/V5/Multiscale.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Near-zero probability bound for the CIR factor

`dfm.calibration.cir-small-ball` · Level B · Certified

**Hypotheses.** Positive CIR parameters and nonnegative factor marginals satisfying the weak generator equation on a finite horizon.

**Conclusion.** At positive times the mass below r is bounded by a constant times the minimum of one and (r/t) to the CIR index.

**Formal proof.** Apply the exponential Markov bound to the exact Laplace transform and estimate its scale from below.

**Scope.** Zero occupation time is compatible with hitting zero.

Lean declaration `LSV.Calibration.CIR.FactorEquation.small_ball`
after `import LSV.Calibration.CIR.SmallBall`. [Lean source](../LSV/Calibration/CIR/SmallBall.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Negative moments from the unweighted Fisher information

`dfm.calibration.cir-fractional-moment` · Level B · Certified

**Hypotheses.** Plain finite-rank Gibbs density with a polynomially controlled barrier and 0 < α < min(ν,1/2).

**Conclusion.** The negative moment of order α times ν − α is bounded by the square root of (1 + M) I.

**Formal proof.** Integrate the derivative of the density times y to the power 1 − α, then apply Cauchy–Schwarz.

**Scope.** This estimate concerns reconstructed sections before the rank limit.

Lean declaration `LSV.Calibration.CIR.Stage.fractional_moment`
after `import LSV.Calibration.CIR.SmallMoment`. [Lean source](../LSV/Calibration/CIR/SmallMoment.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Negative part in the closed stationary CIR energy graph

`dfm.finance.cir-negative-part-closed-energy-graph` · Level B · Certified

**Hypotheses.** The state belongs to the closed weighted energy graph over a locally finite measure.

**Conclusion.** The negative part belongs to the same energy graph, with no increase of its norm. Its weighted derivative coordinates are the negatives of the original coordinates on the strictly negative part of the state.

**Formal proof.** Smooth truncations preserve the compact interior core. Strong square-integrable limits pass the smooth chain rules to the closed graph and then to the exact negative part.

**Scope.** The result provides the spatial negative-part test. The differential energy inequality for the evolving density is a separate premise in the positivity argument.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirClosedEnergyGraph_negativePart`
after `import DufetelleMath.MathematicalFinance.CIRNegativePartGraph`. [Lean source](../DufetelleMath/MathematicalFinance/CIRNegativePartGraph.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Negative-part testing of the local CIR spatial form

`dfm.finance.cir-local-form-negative-part` · Level B · Certified

**Hypotheses.** The stationary CIR factor has shape greater than one. The state belongs to the closed energy graph at either stationary weight, and the form uses bounded physical coefficients.

**Conclusion.** Testing a state against its negative part gives the opposite of the local spatial form on the negative part alone.

**Formal proof.** The closed energy jet of the negative part is supported on the set where the pivot is strictly negative. There the jet of the sum of the state and its negative part is zero. Each local flux and reaction pairing respects these pointwise identities.

**Scope.** The identity is spatial. Passing to the time energy balance also uses the weak time primitive.

Lean declaration `DufetelleMath.MathematicalFinance.cirLocalSpatialForm_negativePart`
after `import DufetelleMath.MathematicalFinance.CIRNegativePartLocality`. [Lean source](../DufetelleMath/MathematicalFinance/CIRNegativePartLocality.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Nonnegative continuous pivot for frozen local CIR evolution

`dfm.finance.cir-frozen-local-pivot-positivity` · Level B · Certified

**Hypotheses.** The physical local CIR form satisfies a Gårding bound. A continuous density pivot represents a weak time primitive solving the homogeneous local equation. Its initial value is nonnegative.

**Conclusion.** The density pivot is nonnegative almost everywhere at every date of the closed evolution interval.

**Formal proof.** The Bochner negative-part test is admissible. Convexity and backward averages give its upper energy increment from the weak time derivative. Locality, Gårding and Gronwall close the sign estimate.

**Scope.** The frozen homogeneous equation and its Gårding bound are hypotheses. The analytic recalibration branch and its identification as a diffusion law require further results.

Lean declaration `DufetelleMath.MathematicalFinance.ae_nonneg_cirLocalEvolution_pivotTrace`
after `import DufetelleMath.MathematicalFinance.CIRLocalPivotPositivity`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLocalPivotPositivity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Nonnegative total density for the stationary CIR reference with fixed correlation

`dfm.finance.cir-stationary-market-positivity` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate and volatility of volatility, b > 1, positive horizon, s ≥ 4. Correlation is continuous in time at each price, bounded by r < 1 with bounded price derivatives through s + 3. Positive reference variance below the common stationary cutoff.

**Conclusion.** On a positive initial duration and all its shorter positive intervals the same market radius gives a locally unique analytic branch. Every solution in the uniqueness ball has positive scalar profiles, relative moments in [1/2,3/2] and nonnegative shifted pivot traces at every date, center and weight.

**Formal proof.** Choose the uniform perturbation tolerance at band zero, then the state and market radii and the duration controlling the center. Use the signed flux identity including the projected rank and stationary defect. The local frozen form preserves the energy margin and the negative-part argument gives the sign, which transfers to the remaining bands and the heavy weight.

**Scope.** No norm continuity in time of the correlation is needed. Unit mass, weak law and prices remain separate obligations.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_positiveMarketBranch`
after `import DufetelleMath.MathematicalFinance.CIRPositiveMarketBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPositiveMarketBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Nonnegative total density on the compensated CIR market branch

`dfm.finance.cir-compensated-market-positivity` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν > 1, positive rate and volatility of volatility, b > 1, positive reference variance below the common compensated cutoff, n ≥ 2. The compensated correlation stays fixed. The scalar market domain is continuous in time with price regularity W^{n+3,∞}.

**Conclusion.** A common market ball on all positive initial intervals gives an analytic locally unique normalized solution. Its relative moments are between one half and three halves and its two positive scalar profiles have the stated quotient and square-root values. The total pivot 1 + u is nonnegative at every date in every band at both weights.

**Formal proof.** Bound the unscaled scalar increments by reducing the branch radius. The compensated center vanishes. Reconstruct the homogeneous local equation with half the reference margin, test the negative part at one band and transfer the sign by trace compatibility.

**Scope.** This proves the density sign and relative calibration identities. The unit mass, diffusion law and marked prices require additional arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_positiveMarketBranch`
after `import DufetelleMath.MathematicalFinance.CIRPositiveMarketBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPositiveMarketBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Nonnegative total light pivot at every date from frozen local equations

`dfm.finance.cir-frozen-pivot-positivity` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, nonnegative horizon, a unit lift in the light graph and a zero-trace perturbation. Almost every date admits frozen local coefficients with the homogeneous total equation and a common Gårding bound.

**Conclusion.** One plus the continuous light pivot trace is nonnegative almost everywhere in space at every date, including both endpoints.

**Formal proof.** Select spatial coefficient classes separately at each good date. Locality identifies the negative part test. Apply the shifted energy estimate to the graph representatives. The companion theorem constructs the same equation and half the reference energy margin from signed flux data and a small coefficient increment.

**Scope.** Applying this criterion to the analytic branches still requires their specific coefficient bounds and observations. It gives no mass or price identity.

Lean declaration `DufetelleMath.MathematicalFinance.ae_nonneg_cirFrozenEvolution_pivotTrace`
after `import DufetelleMath.MathematicalFinance.CIRFrozenPivotCriterion`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFrozenPivotCriterion.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Obstruction to zero extension in W¹,¹ at index at most one

`dfm.calibration.cir-trace` · Level B · Certified

**Hypotheses.** CIR marginal equation at index at most one, positive time and an integrable nonnegative joint density extended by zero with the prescribed second marginal.

**Conclusion.** No integrable weak vertical derivative exists even for tensor tests.

**Formal proof.** Integrate out price with smooth cutoffs. A bounded continuous zero trace forces the scaled Laplace transform to vanish, contradicting its lower bound.

**Scope.** The obstruction concerns the zero extension across the boundary.

Lean declaration `LSV.Calibration.CIR.FactorEquation.trace`
after `import LSV.Calibration.CIR.SmallBall`. [Lean source](../LSV/Calibration/CIR/SmallBall.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### One Borel conditional variance at every integrable date

`dfm.calibration.fixed-date-conditional` · Level B · Certified

**Hypotheses.** A V5 solution, a fixed date in the closed horizon and integrability of the input variance on that date.

**Conclusion.** The same positive Borel function represents the conditional expectation given the price at each such date.

**Formal proof.** Disintegrate the state kernel jointly in time and price and verify the defining conditional expectation integrals. A discounted Lyapunov test supplies the moments for dominated loadings.

**Scope.** The null set can depend on the date. Identification with the coefficient in the equation holds almost everywhere in the scalar occupation measure.

Lean declaration `LSV.Calibration.V5.Solution.fixedMean_conditional`
after `import LSV.Calibration.V5.DateMean`. [Lean source](../LSV/Calibration/V5/DateMean.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### One additional price derivative for square-root observations of CIR states

`dfm.finance.cir-square-root-energy-jet` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, nonnegative horizon, either CIR weight, local finiteness of the energy measures and a physical weak energy jet of order n.

**Conclusion.** The factor-valued observations of √y times the state form a square-time price jet through order n + 1. Its norm at each center is bounded by an explicit multiple of the energy jet norm. Weak tests hold on a common full set of times and the unweighted representatives agree across price centers.

**Formal proof.** Identify the price derivative by the horizontal component of the closed energy graph. Use Hardy for the first coordinate and the rescaled horizontal component for the last. Transfer to factor sections by the pivot isometry and compare representatives under changes of center.

**Scope.** The bound concerns the square-time fibres. The essential time bound on low light orders also uses the heavy pivot.

Lean declaration `DufetelleMath.MathematicalFinance.isCIRFibreJet_of_energy`
after `import DufetelleMath.MathematicalFinance.CIREnergyFibreSeq`. [Lean source](../DufetelleMath/MathematicalFinance/CIREnergyFibreSeq.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### One-factor Bergomi calibration for a positive Borel forward curve

`dfm.calibration.bergomi` · Level B · Certified

**Hypotheses.** (H), positive mean reversion and volatility of volatility, constant correlation of modulus below one, any finite positive Borel curve, zero initial factor and finite initial price expectation.

**Conclusion.** Weak and strong calibration for every exponential Lyapunov order above twice the volatility of volatility.

**Formal proof.** Compute the geometric scale, cancel the forward curve pointwise, then control both tails by a sum of exponentials.

**Scope.** Exponential kernel in one Markov factor only. The unleveraged model needs an integrable input curve.

Lean declaration `LSV.Calibration.V5.Bergomi.existence`
after `import LSV.Calibration.V5.BergomiTheorem`. [Lean source](../LSV/Calibration/V5/BergomiTheorem.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Operator-norm bound for the physical CIR price commutator

`dfm.finance.cir-physical-spatial-price-commutator` · Level B · Certified

**Hypotheses.** The gamma shape exceeds one. The original horizontal coefficients and transformed price score are bounded, and all six translated coefficient defects have a common essential supremum bound.

**Conclusion.** The commutator norm on the closed physical graph is at most the coefficient defect bound times the spatial form perturbation constant and the exponential translation cost.

**Formal proof.** Translate the currents, gamma moments and test scores, transpose the density ratio, and bound the difference of the resulting spatial forms using the linear coefficient maps.

**Scope.** The local form has a parallel bound with its local current constant. Bounds on the coefficient defects enter as hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.norm_cirLinearizedSpatialForm_priceCommutator_le`
after `import DufetelleMath.MathematicalFinance.CIRSpatialPriceCommutator`. [Lean source](../DufetelleMath/MathematicalFinance/CIRSpatialPriceCommutator.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Operator-norm continuity of the CIR spatial form families

`dfm.finance.cir-spatial-form-coefficient-continuity` · Level B · Certified

**Hypotheses.** The physical coefficient paths are continuous in their essential supremum norms. The stationary gamma shape exceeds one and the rate is positive.

**Conclusion.** The actual stationary CIR spatial form including rank one varies continuously in operator norm, at either factor weight.

**Formal proof.** Multiplication by a bounded coefficient varies linearly and continuously as an operator on the pivot. Compose the multiplier maps with the bounded graph coordinates and moment lifts.

**Scope.** The coefficient topology is the essential supremum norm.

Lean declaration `DufetelleMath.MathematicalFinance.continuous_cirLinearizedSpatialForm`
after `import DufetelleMath.MathematicalFinance.CIRSpatialFormContinuity`. [Lean source](../DufetelleMath/MathematicalFinance/CIRSpatialFormContinuity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Optimality of the penalized conditional Gibbs density

`dfm.calibration.penalized-conditional-entropy` · Level B · Certified

**Hypotheses.** Fix a positive time, a probability measure on prices, bounded continuous tests, a positive penalty parameter and a Lyapunov weight large enough for the integrable envelope.

**Conclusion.** For every prescribed vector there is a unique dual optimizer and an almost everywhere unique primal density. Their values agree and the density preserves all integrable price observables.

**Formal proof.** Normalize the exponential family on each fibre. Use the exact relative entropy gap and invert the corrected moment map.

**Scope.** This is a fixed-time statement. The parameter estimate uses the sup norm on vectors. Stage.continuous_solution treats varying times and price laws.

Lean declaration `LSV.Calibration.V5.Stage.optimality`
after `import LSV.Calibration.V5.Gibbs`. [Lean source](../LSV/Calibration/V5/Gibbs.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Orthogonal Brownian rotation with a pointwise correlation gap

`dfm.calibration.rotation-pointwise` · Level B · Certified

**Hypotheses.** Continuous Brownian drivers with product compensator given by a progressive correlation of absolute value strictly below one, in a relatively complete filtration.

**Conclusion.** A Brownian coordinate orthogonal to the retained driver with joint Gaussian independent increments and the correct covariance with the other driver.

**Formal proof.** Subtract the projection onto the retained driver. Normalize the residual by its own bracket via a finite-energy integral and identify both cross compensators.

**Scope.** No uniform lower bound on the gap is required. Perfect correlation is excluded.

Lean declaration `LSV.Calibration.V5.pointwise_rotation`
after `import LSV.Calibration.V5.Rotation`. [Lean source](../LSV/Calibration/V5/Rotation.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Parabolic interior gradient estimate with divergence forcing for every 1 < p < ∞

`dfm.calibration.cir-interior-lp` · Level B · Certified

**Hypotheses.** A regular strip solution of ∂ₜZ = ∂ₓ(A Zₓ + D Z + F) with elliptic A Lipschitz in space and bounded D. The inner region has a fixed size bound and a positive parabolic margin inside a compact outer region, up to the terminal date.

**Conclusion.** For every real p > 1, the interior Lp norm of the spatial derivative is bounded by C times the sum of the outer Lp norms of Z and F. The constant is uniform in the position, solution and coefficients with common bounds.

**Formal proof.** Use Caccioppoli at two, then Vitali selection and dyadic integration of quadratic tails above two. Below two, solve the adjoint problem for finite cosine tests, integrate by parts and take a norming limit. Parabolic rescaling and subdivision remove the smallness condition on the Lipschitz constant.

**Scope.** The strip class has bounded measurable representatives, a continuous gradient and the time identity for the derivative of the flux. The estimate applies to the regular flows used in CIR Lemma 2.

Lean declaration `LSV.Calibration.CIR.InteriorLp.estimate_sixteen`
after `import LSV.Calibration.CIR.InteriorLp`. [Lean source](../LSV/Calibration/CIR/InteriorLp.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Pathwise comparison of two nonnegative CIR factors on the same input

`dfm.calibration.cir-factor-unique` · Level B · Certified

**Hypotheses.** Two adapted continuous solutions of the driven CIR coordinate, nonnegative paths and common initial state and Brownian inputs in either convention.

**Conclusion.** The factors agree at all times almost surely, including through visits to zero.

**Formal proof.** Localize at upper spatial exits and test the difference with smooth approximations of the absolute value. The drift is dissipative and the bracket has the square-root modulus.

**Scope.** This compares only the factor coordinate.

Lean declaration `LSV.Calibration.CIR.factor_unique`
after `import LSV.Calibration.CIR.FactorComparison`. [Lean source](../LSV/Calibration/CIR/FactorComparison.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Physical Bochner flux load agreement at the two stationary CIR weights

`dfm.finance.cir-bochner-load-two-weight-agreement` · Level B · Certified

**Hypotheses.** The CIR shape is greater than one. The light normalized flux is the restriction of the heavy flux. The horizontal scores agree and the heavy vertical score is the logarithmic derivative of its factor weight.

**Conclusion.** The physical Bochner loads agree on every compact interior light test and its divided heavy lift, almost everywhere in time.

**Formal proof.** At each time, the derivative of the divided heavy test cancels the heavy vertical score. The flux and score restrictions then identify the pairings under the light measure.

**Scope.** The theorem supplies the matching-source hypothesis for the two-weight evolution.

Lean declaration `DufetelleMath.MathematicalFinance.cirBochnerFluxLoad_weight_agreement`
after `import DufetelleMath.MathematicalFinance.CIRBochnerLoadWeightAgreement`. [Lean source](../DufetelleMath/MathematicalFinance/CIRBochnerLoadWeightAgreement.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical CIR inverse for pointwise time-continuous correlations

`dfm.finance.cir-pointwise-stationary-higher-physical-inverse` · Level B · Certified

**Hypotheses.** Initial exponent b > 1, shape ν > 1, positive rate and ξ. At each price the correlation is time-continuous, uniformly bounded in modulus by r < 1 and has bounded price derivatives through s+3, where s ≥ 4. The variance lies strictly between zero and the first-order cutoff.

**Conclusion.** The physical flux-to-state map at zero initial trace is linear, continuous and causal with a common bound for all initial intervals. It controls the light order s and heavy order s−1. The positive cutoff does not depend on s.

**Formal proof.** Convex temporal approximations preserve the first-order and higher budgets. The multiplier acts by the given correlation almost everywhere. Strong convergence on the space and dual preserves invertibility by separation of the closed range. Weak compactness of the time graph passes every derivative estimate to the limit.

**Scope.** The result concerns the physical linearized equation. The nonlinear calibrated branch and the probabilistic representation of its prices are separate assertions.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_higherPhysicalInverse`
after `import DufetelleMath.MathematicalFinance.CIRPointwisePhysicalInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPointwisePhysicalInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical CIR linearized spatial form on the closed energy graph

`dfm.finance.cir-linearized-spatial-energy-form` · Level B · Certified

**Hypotheses.** The CIR gamma shape exceeds one and the rate is positive. The bounded coefficients are classes in the physical L-infinity pivot, at either stationary weight.

**Conclusion.** The full spatial form is a continuous bilinear map on the closed energy graph. It agrees with the actual normalized horizontal and vertical currents paired with the weighted test coordinates, and the scalar reaction paired with the state.

**Formal proof.** Lift the original gamma moments along the two normalized factor profiles. Combine their rank-one terms with local affine Hardy multipliers and pair the resulting pivot states by the real L2 inner product.

**Scope.** The stationary spatial identity is independent of the Gårding inequality and of the time-dependent inverse.

Lean declaration `DufetelleMath.MathematicalFinance.cirLinearizedSpatialForm_integral`
after `import DufetelleMath.MathematicalFinance.CIRLinearizedSpatialForm`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLinearizedSpatialForm.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical Markov kernels for CIR pricing evolutions

`dfm.finance.cir-pricing-transition-kernels` · Level B · Certified

**Hypotheses.** Shape ν above one, positive rate, a regular product reference on the pricing horizon and a positive conservative CIR pricing evolution.

**Conclusion.** For the same physical time steps as the variational adjoint, a Markov family on price and factor transports all nonnegative initial light densities to the propagated densities against the terminal product references. Composition is valid almost everywhere under the initial reference for each ordered triple.

**Formal proof.** The regular density ratio gives absolute continuity and the light terminal functional. Apply the positive L² representation to the interval operators, using signed mass, identity and composition from the pricing evolution.

**Scope.** A law on continuous trajectories and uniqueness of the frozen diffusion still require separate proofs.

Lean declaration `DufetelleMath.MathematicalFinance.IsCIRPricingEvolution.transitionKernels`
after `import DufetelleMath.MathematicalFinance.CIRPriceKernel`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPriceKernel.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical generator identity between arbitrary CIR fixing dates

`dfm.finance.cir-band-steps-generator` · Level B · Certified

**Hypotheses.** Positive rate, shape ν above one, an ordered interval in the horizon and the central light transitions from its left endpoint. Spatial regularity of the scalar fields, the two logarithmic reference identities and the moving normalized product reference.

**Conclusion.** Every signed square integrable initial relative density satisfies the weak generator identity between the given dates. The generator integral is integrable over the time interval. The test may touch the factor boundary. The companion mass identity holds over the same interval.

**Formal proof.** Identify each shorter terminal step with the continuous trace, translate the reference, prove the local generator equation from the five fields, and apply the moving test identity followed by the change of density at both endpoints.

**Scope.** These are signed integral identities. Constructing the path measure and proving uniqueness for the diffusion remain separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.cirBandSteps_generator`
after `import DufetelleMath.MathematicalFinance.CIRBandStepsGenerator`. [Lean source](../DufetelleMath/MathematicalFinance/CIRBandStepsGenerator.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical generator of the perturbed compensated Gaussian branch

`dfm.finance.cir-compensated-generator-perturbed-markets` · Level B · Certified

**Hypotheses.** The hypotheses of the compensated projection theorem, with the same positive variance cap and any order n at least two.

**Conclusion.** At every date on each initial interval the five physical generator coefficients have finite absolute integrals under the projected state law, also jointly for any finite time measure. The variances and cross covariance agree with the two perturbed diffusion amplitudes and the additive correlation on the closed half-plane. Both amplitudes and the determinant are positive in the interior.

**Formal proof.** Jointly measurable bounded multipliers reduce all five integrals to the first factor moment. The positive calibrated root identifies price volatility, and scaling the compensating correlation before adding its increment identifies covariance even at zero correlation.

**Scope.** These are identities for the coefficients of the generator. The weak evolution and the existence of a diffusion realizing the perturbed laws require further arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_generatorPerturbedMarkets`
after `import DufetelleMath.MathematicalFinance.CIRGeneratorPerturbedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRGeneratorPerturbedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical generator of the perturbed stationary branch

`dfm.finance.cir-stationary-generator-perturbed-markets` · Level B · Certified

**Hypotheses.** The stationary projection theorem, with s at least four and a prescribed bounded correlation continuous in time at each price. The variance threshold is independent of the order.

**Conclusion.** On each nonempty initial interval up to the common positive duration, the same analytic branch realizes the marked projection and integrates the five physical coefficients at each date and for arbitrary finite time weights. The drift, variances and cross covariance are identified pointwise including at zero factor, with positive determinant for every positive factor.

**Formal proof.** Use the bounded value of the stationary covariance jet and restrict the reference correlation to the shorter interval. Combine the space-time first-moment criterion with the pointwise perturbation margins and the scalar calibration of the same state.

**Scope.** Strict positivity of the covariance determinant holds in the interior. This statement does not assert a perturbed path law or perturbed option prices.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_generatorPerturbedMarkets`
after `import DufetelleMath.MathematicalFinance.CIRGeneratorPerturbedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRGeneratorPerturbedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical joint pivot realization of the two-weight CIR product

`dfm.finance.cir-joint-pivot-product` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, nonnegative horizon, locally finite energy measures, order n ≥ 2, scalar multiplier of order s = n + 1 and a paired physical energy jet of order n.

**Conclusion.** The product of the multiplier by √y times the state has price jets in the joint price-factor pivots through s + 1 and s, with the original section bounds. All compact interior tests hold at common dates. The physical representatives agree across centers and between weights at all shared orders.

**Formal proof.** Invert the isometry of factor sections in square time. Use scalar pairings of sections to identify the strong derivative of price translations and hence all interior weak tests. Reconstruct the two jets and transfer the changes of center and factor measure.

**Scope.** The result concerns the product before application of the first-order source operators.

Lean declaration `DufetelleMath.MathematicalFinance.cirPairedEnergyJet_scalarPivotProduct`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalPivotProduct`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalPivotProduct.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical light-band trace of the joint price and covariance currents

`dfm.finance.cir-joint-current-trace` · Level B · Certified

**Hypotheses.** Shape ν above one, positive rate and horizon, locally finite physical measures, bounded reference score and covariance jets, and the joint action of the paired flux operators.

**Conclusion.** At almost every date in each light band the value and derivative of each multiplier enter the corresponding channel by the product rule. Both channels act on the total state, including the unit lift.

**Formal proof.** Read the principal pair and differentiated pair separately, identify their sums on the light trace and apply the scalar Leibniz identity pointwise.

**Scope.** The result identifies the two horizontal source channels. The vertical factor current uses its own Hardy realization.

Lean declaration `DufetelleMath.MathematicalFinance.cirJointSourceAction_light`
after `import DufetelleMath.MathematicalFinance.CIRJointCurrentTrace`. [Lean source](../DufetelleMath/MathematicalFinance/CIRJointCurrentTrace.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical load equations of the CIR two-weight solve

`dfm.finance.cir-physical-two-weight-solve-equations` · Level B · Certified

**Hypotheses.** Bounded coefficient classes and continuous linear equivalences for the complete light and local heavy zero-trace evolutions.

**Conclusion.** The complete light state solves the restricted raw flux equation. The heavy state solves the raw load plus the projected rank correction formed from that light state.

**Formal proof.** The diagonal equivalences cancel their inverse applications. Linearity of the physical load identifies the sum of the heavy dual loads with the load of the sum of the normalized flux pairs.

**Scope.** The equations concern the stated diagonal evolutions on their stationary energy graphs.

Lean declaration `DufetelleMath.MathematicalFinance.cirPhysicalPairedSolve_equations`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalPairedSolveEquations`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalPairedSolveEquations.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical mass conservation for signed CIR pivot data

`dfm.finance.cir-pivot-mass-balance` · Level B · Certified

**Hypotheses.** Gamma shape above one, positive rate, moving reference ratio with controlled derivatives, a variational propagation and the local generator equation almost everywhere along the chosen state.

**Conclusion.** The physical mass pairing of the continuous trace equals its initial value at every date. The initial density can be any signed element of the central light pivot.

**Formal proof.** Lift the primitive in the energy dual to all dates, pair against the moving mass test and cancel its derivative against the reaction. The corrected spatial gradient vanishes.

**Scope.** A mark can change the total mass. The identity applies between successive observations.

Lean declaration `DufetelleMath.MathematicalFinance.cirPivotAction_massBalance`
after `import DufetelleMath.MathematicalFinance.CIRPivotMassBalance`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPivotMassBalance.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical price coefficients in the factor-valued CIR pivot

`dfm.finance.cir-pivot-coefficient-fibre-realization` · Level B · Certified

**Hypotheses.** Fixed stationary gamma parameters, either factor weight, and a bounded price coefficient on a price band.

**Conclusion.** The isometric factor-section map intertwines multiplication by the lifted physical price coefficient with scalar multiplication of the factor-valued price sections.

**Formal proof.** The gamma factors have finite measures and second-countable real L² spaces. Apply Fubini to the representatives of the joint multiplier and use the exact scalar multiplication of each factor section.

**Scope.** The physical coefficient is a price-only scalar in the essential supremum class.

Lean declaration `DufetelleMath.MathematicalFinance.cirProductPivotSections_coefficientMul`
after `import DufetelleMath.MathematicalFinance.CIRProductPivotSections`. [Lean source](../DufetelleMath/MathematicalFinance/CIRProductPivotSections.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical variance projection for the compensated CIR market branch

`dfm.finance.cir-compensated-market-projection` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν > 1, positive rate and volatility of volatility, b > 1, positive reference variance below the common compensated cutoff, n ≥ 2. The compensated correlation stays fixed. The scalar market domain is continuous in time with price regularity W^{n+3,∞}.

**Conclusion.** At every date the physical price marginal has density 1 + m₀ against the compensated reference price law. The instantaneous variance and the perturbed target agree against all bounded Borel tests of price. The law is narrowly and setwise continuous. All absolute factor moments are continuous, and every drift and covariance entry is integrable in space and time.

**Formal proof.** Use a continuous density in the central light pivot with a bounded moving reference ratio. Square-integrable tests give continuity of moments and set probabilities. Integrate the actual trace against gamma and cancel the relative first moment using the positive multiplier and its denominator bound.

**Scope.** This identifies the variance projection of the physical probability curve. The generator equation and realization on path space are separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_calibratedMarketBranch`
after `import DufetelleMath.MathematicalFinance.CIRCalibratedMarketBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCalibratedMarketBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical variance projection for the stationary CIR market branch

`dfm.finance.cir-stationary-market-projection` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate and volatility of volatility, b > 1, positive horizon, s ≥ 4. Correlation is continuous in time at each price, bounded by r < 1 with bounded price derivatives through s + 3. Positive reference variance below the common stationary cutoff.

**Conclusion.** On all initial intervals within a common positive duration the physical law is continuous for all Borel sets, with continuous absolute factor moments of every natural order. The five drift and covariance entries are integrable. The calibrated variance projects to the target under the actual perturbed price marginal at every date.

**Formal proof.** Identify both scalar representatives with gamma integrals of the light state. Test the variance against bounded functions of price, using the zeroth and first normalized moments. Uniform bounds for the covariance and continuous representatives control the generator entries for any finite time measure.

**Scope.** No zero price marginal of the perturbation is imposed. The weak generator, path law and marked prices require additional arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_calibratedMarketBranch`
after `import DufetelleMath.MathematicalFinance.CIRCalibratedMarketBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCalibratedMarketBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positive analytic evolution for a frozen CIR triple of relative fields

`dfm.finance.cir-frozen-jet-propagation` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, a fixed band and weight, and a nonnegative horizon. A bounded measurable reference form satisfies Gårding with positive margin κ. The two relative increments and the first price derivative of the first increment have linear spatial evaluations, joint measurability and a uniform jet bound. The perturbation budget at tolerance ε is at most κ/2.

**Conclusion.** A single analytic family represents the price, current and covariance variations. Wherever the jet bound is at most ε, the action retains margin κ/2. It gives analytic energy and continuous pivot solution maps and preserves positivity at every date.

**Formal proof.** Lift the affine variation of the horizontal triple through its bounded space-time action. Control the current including the derivative term by the relative coefficient estimate. Apply the positive analytic propagation theorem on the invertible set.

**Scope.** The reference fields and their Gårding margin are inputs. The analytic statements concern a variational evolution on a fixed band.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirFrozenJetPropagation`
after `import DufetelleMath.MathematicalFinance.CIRFrozenJetPropagation`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFrozenJetPropagation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positive evolution from marked adjoints with a unique spatial form

`dfm.finance.cir-form-adjoint-evolution` · Level B · Certified

**Hypotheses.** A marked variational adjoint on all measurable fixing schedules on a light energy band. Every represented form at a given date and the given market is unique.

**Conclusion.** There is a single positive evolution for every shifted interval of the chosen clock. It has identity on the diagonal, composes exactly and agrees with any terminal operator for the same forms.

**Formal proof.** Use the constant unit mark to deduce positivity on all nonnegative initial densities. Apply variational uniqueness and time translation to independent interval realizations.

**Scope.** A statement on the light Hilbert space. Mass and identification of the physical generator need separate arguments.

Lean declaration `DufetelleMath.MathematicalFinance.HasCIRFormAdjoint.evolution`
after `import DufetelleMath.MathematicalFinance.CIRFormEvolution`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFormEvolution.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positive mean-reverting factor with multiplicative volatility

`dfm.calibration.multiplicative-factor` · Level B · Certified

**Hypotheses.** Assume Target, positive constant mean reversion, level and volatility, V = y, factor diffusion σy and Borel correlation ρ(t,x) uniformly separated from ±1. The initial factor is positive, the price integrable and both moments of orders m and −m finite for some m > 2.

**Conclusion.** One calibrated weak law has the density and log conditional moment estimates for 1 < r < 2m/(m+2). The same law has a strong realization when correlation depends only on time.

**Formal proof.** Use the potential 1 + y^m + y^(−m) and verify the directional bounds. Lipschitz comparison proves pathwise uniqueness for the factor driven by both noises.

**Scope.** The strong conclusion requires price-independent correlation in this example. The critical exponent is excluded.

Lean declaration `LSV.Interval.Multiplicative.calibrated_existence`
after `import LSV.Autonomous.Application`. [Lean source](../LSV/Autonomous/Application.lean)

[Related Lean applications](../docs/EXISTENCE_FORTE.md)

### Positive pricing evolution on the compensated CIR market branch

`dfm.finance.cir-compensated-pricing-branch` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one, positive variance below the compensated cap, finite jet index n ≥ 2.

**Conclusion.** One market radius works on all positive initial subintervals. Each market on the open ball carries the signed variational adjoint and a positive evolution on the light pivot. It composes across dates and obeys the actual mass and generator identities between any two dates. The scalar fields are the analytic increments of the calibrated state.

**Formal proof.** Match the spatial and temporal scores of the compensated density with the light form and the reaction. Apply continuous differentiability of the observed scalar jets and the interval evolution theorem.

**Scope.** A transition operator on densities is obtained. Path-space realization and identification with the diffusion expectation require additional arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_pricingBranch`
after `import DufetelleMath.MathematicalFinance.CIRPricingBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPricingBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positive pricing evolution on the stationary CIR market branch

`dfm.finance.cir-stationary-pricing-branch` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one and positive variance below the stationary cap. Order s ≥ 4, pointwise time continuity of correlation, strict uniform bound below one in absolute value and bounded price derivatives through order s+3.

**Conclusion.** One market ball and one positive duration work on all shorter initial intervals. Each market in the open ball carries the signed variational adjoint and the consistent positive evolution on the light pivot. Transitions preserve signed mass and solve the generator equation with the fields of the calibrated branch.

**Formal proof.** Use the stationary density ratio with zero time derivative and the covariance slices from the pointwise reference. The continuously differentiable scalar evaluation gives the price derivative in the horizontal flux. Apply the same evolution theorem at each market.

**Scope.** The duration and market radius may depend on the order. The variance cap remains unchanged. Identification of marked prices on path space is separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_pricingBranch`
after `import DufetelleMath.MathematicalFinance.CIRPricingBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPricingBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positive propagation from measurable frozen CIR coefficients

`dfm.finance.cir-positive-measurable-propagation` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, nonnegative finite horizon, a fixed band and either weight. Six measurable bounded fields as in the space-time construction. The local forms satisfy a common Gårding inequality almost everywhere with positive lower bound and nonnegative pivot penalty.

**Conclusion.** There are bounded linear solution maps from arbitrary pivot data to the continuous pivot trace and to the time L² energy state. They solve the evolution for the represented action and preserve nonnegativity at every date.

**Formal proof.** Apply the Gårding inverse to the represented action. The negative-part identity of the local form yields positivity for energy data, and density extends it to the full pivot.

**Scope.** The result is variational. Matching the marked propagation with a diffusion law requires further work.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirPositiveMeasurablePropagation`
after `import DufetelleMath.MathematicalFinance.CIRPositivePivotAction`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPositivePivotAction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positivity and prescribed probability marginals for frozen affine CIR solutions

`dfm.finance.cir-frozen-affine-positive-probability` · Level B · Certified

**Hypotheses.** Fixed stationary gamma parameters, either factor weight, a frozen local CIR equation with a Gårding bound, an affine zero-trace correction with initial relative density one, almost-everywhere original-gamma centering of that correction, and prescribed price probability measures absolutely continuous with respect to the price band.

**Conclusion.** The relative continuous pivot is nonnegative at every date. The weak affine solution defines, at almost every date, a probability measure with the prescribed price marginal.

**Formal proof.** Pass from the zero-trace graph to whole-line representatives and apply the local negative-part energy estimate. Use the original gamma marginal of the correction to identify the price projection and unit mass of the relative density.

**Scope.** The hypothesis supplies the frozen homogeneous affine equation and centering of its weak solution.

Lean declaration `DufetelleMath.MathematicalFinance.ae_exists_cirAffineLocalEvolution_probability`
after `import DufetelleMath.MathematicalFinance.CIRAffinePositiveProbability`. [Lean source](../DufetelleMath/MathematicalFinance/CIRAffinePositiveProbability.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positivity for frozen CIR propagation from the full pivot

`dfm.finance.cir-frozen-positive-pivot-propagation` · Level B · Certified

**Hypotheses.** The bounded frozen local CIR form satisfies a common Gårding estimate and has its zero-trace inverse. The spatial domain is dense in the pivot and the initial pivot state is nonnegative.

**Conclusion.** The homogeneous continuous density trace is nonnegative almost everywhere at every date of the closed interval.

**Formal proof.** The affine graph with initial data in the spatial domain satisfies the weak local equation and its negative part energy estimate. The positive-part lift gives density of positive states and continuity preserves their sign in the pivot.

**Scope.** The frozen operator and its inverse are data for the theorem. Constructing the nonlinear recalibration and identifying the associated diffusion law are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.ae_nonneg_cirLocalDenseInitialPivotTrace`
after `import DufetelleMath.MathematicalFinance.CIRLocalDensePivotPositivity`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLocalDensePivotPositivity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Prescribed original Brownian drivers in the Jacobi model

`dfm.calibration.jacobi-original` · Level B · Certified

**Hypotheses.** The Jacobi assumptions and the same two initial inverse moment bounds as in the price-driven theorem.

**Conclusion.** Two strong solution maps realize the same calibrated law, one for each convention. The original factor noise alone drives the variance, and both prices are true martingales.

**Formal proof.** Recover the independent pair on the selected law, compare the scalar factor with zero auxiliary correlation, then transfer both log and cash equations by a causal decoder.

**Scope.** The two maps act on their respective Brownian inputs. Uniqueness concerns a fixed marginal mean.

Lean declaration `LSV.Calibration.V5.Jacobi.Orders.both_drivers`
after `import LSV.Calibration.V5.JacobiDrivers`. [Lean source](../LSV/Calibration/V5/JacobiDrivers.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Prescribed probability marginals of a frozen affine CIR solution at every date

`dfm.finance.cir-frozen-affine-probability-every-date` · Level B · Certified

**Hypotheses.** Fixed stationary gamma parameters, a frozen local CIR equation with a Gårding bound, an affine zero-trace correction with initial relative density one, almost-everywhere original-gamma centering of that correction, and prescribed price probability measures absolutely continuous with respect to the price band.

**Conclusion.** At every date, the frozen affine solution defines a probability measure with its prescribed price marginal.

**Formal proof.** The frozen equation gives nonnegativity in the continuous pivot. The bounded marginal observation extends the almost-everywhere centering to every time. Integrating out the original gamma factor then fixes the price marginal and total mass.

**Scope.** The hypothesis supplies the frozen homogeneous affine equation and centering of its weak solution.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirAffineLocalEvolution_probability_every_date`
after `import DufetelleMath.MathematicalFinance.CIRAffineProbabilityEveryDate`. [Lean source](../DufetelleMath/MathematicalFinance/CIRAffineProbabilityEveryDate.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Prescribed probability marginals of the continuous CIR pivot at every date

`dfm.finance.cir-continuous-pivot-probability` · Level B · Certified

**Hypotheses.** Fixed stationary gamma parameters, a zero-trace evolution with centered Bochner state, a nonnegative relative pivot at each time, and prescribed price probabilities absolutely continuous with respect to the price band.

**Conclusion.** At every date, the relative pivot defines a probability measure with the prescribed price marginal.

**Formal proof.** The original gamma marginal is a bounded pivot observation compatible with the state observation almost everywhere. Uniqueness of continuous representatives then gives a centered pivot at every date. The relative density transfers this centering to the prescribed price probability.

**Scope.** The hypothesis supplies positivity of the relative pivot.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCenteredTimePivot_probability`
after `import DufetelleMath.MathematicalFinance.CIRTimePivotProbability`. [Lean source](../DufetelleMath/MathematicalFinance/CIRTimePivotProbability.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Preservation of conditional first moments in the CIR Young limit

`dfm.calibration.cir-young-admissible` · Level B · Certified

**Hypotheses.** A Young limit of the truncated calibrated solutions with integrable initial factor.

**Conclusion.** Almost every limit state has a strictly positive factor almost surely, a finite first moment and the recorded mean equal to that moment. The barycentre is the joint occupation law and its conditional first moment is integrable.

**Formal proof.** Test against products and integrate narrow convergence over time. Clip the deficit of each truncated moment at one. Estimate its integral by the unconditional tail in (37) and pass to the limit twice.

**Scope.** The subsequent concentration theorem rules out oscillations between admissible states.

Lean declaration `LSV.Calibration.CIR.FirstMoment.Young.admissible`
after `import LSV.Calibration.CIR.YoungAdmissible`. [Lean source](../LSV/Calibration/CIR/YoungAdmissible.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Price and covariance product terms in the physical two-weight CIR source norm

`dfm.finance.cir-price-covariance-source` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, nonnegative horizon, locally finite energy measures, n ≥ 2, two uniform scalar multipliers of order s = n + 1, a paired energy state of order n, a real variance level, and measurable price score and covariance fields with bounded classical price jets through s and s + 1 respectively.

**Conclusion.** The two normalized first-order expressions acting on the scalar multiples of √y times the state are realized simultaneously in the source space of the inverse. The value coefficients are a₀ √(rate/ν) (1 + Qx/Q) / 2 and cx + c Qx/Q. The explicit bound uses the two scalar norms, the paired state norm and the coefficient budgets, independently of the localization center and horizon.

**Formal proof.** Compute the classical coefficient jets using the finite binomial formula. Use the extra horizontal price derivative, the low light coordinates controlled by the heavy pivot, and the two-weight product theorem. Reconstruct the physical pivot expressions and assemble both components in a single paired source.

**Scope.** This bound covers the products with the state. Pure scalar terms, analytic composition with the conditional moments, the nonlinear fixed point and probability conclusions are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.cirPairedEnergyJet_priceCovarianceSource`
after `import DufetelleMath.MathematicalFinance.CIRPriceCovarianceSource`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPriceCovarianceSource.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Price center transport of the compensated CIR physical solves

`dfm.finance.cir-compensated-gaussian-solve-center-transport` · Level B · Certified

**Hypotheses.** The physical fluxes agree in the respective localization measures and the target evolution is injective.

**Conclusion.** The complete light solutions agree after changing price band. The companion theorem gives the same conclusion for the ranked heavy solve once the light states match.

**Formal proof.** The almost-everywhere coefficient representatives come from the same bounded physical paths. The test coefficient transports with the difference of weight scores. The raw and projected rank loads then intertwine with the time-graph transport.

**Scope.** The transport applies to the compensated Gaussian reference and the stated matching flux representatives.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussianLightSolve_changeCenter`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalSolveCenters`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalSolveCenters.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Price derivative budgets for positive CIR relative multipliers

`dfm.finance.cir-relative-multiplier-slope-bound` · Level B · Certified

**Hypotheses.** The three scalar relative perturbations have absolute values at most one quarter at a given price. Their price derivatives have a common bound.

**Conclusion.** The relative quotient and its positive square root have first price derivative bounded by seven times the perturbation slope budget.

**Formal proof.** The quotient is bounded below by 9/20 and above by 25/12. The product and quotient rules bound its derivative. The square root derivative has a denominator at least one.

**Scope.** The estimate is pointwise and first order. The full nonlinear branch also requires bounds in the physical mixed time and price norms.

Lean declaration `DufetelleMath.MathematicalFinance.cirRelativeScalarMultiplier_deriv_le`
after `import DufetelleMath.MathematicalFinance.CIRRelativeScalarMultiplierBounds`. [Lean source](../DufetelleMath/MathematicalFinance/CIRRelativeScalarMultiplierBounds.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Price derivative of log mass ratios (10.3)

`dfm.calibration.cir-dynamic-gradient` · Level B · Certified

**Hypotheses.** Selected quadratic construction, positive CIR index and an arbitrary dyadic scale. Integrability of the regular cost in (10.2) is used for the section derivative identity.

**Conclusion.** The derivative of the logarithmic ratio is bounded by an index-dependent constant times the square root of X divided by the product of the radius and the biased mass.

**Formal proof.** Apply the bounded multiplier projection twice. An integrating factor gives the weak logarithmic chain rule from local integrability of the quotient.

**Scope.** The estimates hold almost everywhere. The Borel versions may differ from their absolutely continuous representatives.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.estimate_three`
after `import LSV.Calibration.CIR.DynamicGradient`. [Lean source](../LSV/Calibration/CIR/DynamicGradient.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Price differentiability of CIR coefficient families in bounded time norm

`dfm.finance.cir-bochner-price-coefficient-regularity` · Level B · Certified

**Hypotheses.** The bounded spatial and time coefficient classes have representatives with a classical price derivative. The price derivative is Lipschitz with a common constant at almost every time.

**Conclusion.** Translation of the spatial coefficient has the prescribed derivative in the essential supremum Bochner norm.

**Formal proof.** The scalar Taylor estimate bounds the remainder pointwise by a uniform quadratic function of the displacement. Quasi-invariance transfers the remainder to bounded coefficients, and its time-uniform bound gives the strong derivative.

**Scope.** The coefficient and the prescribed derivative are bounded Bochner classes at the chosen stationary weight.

Lean declaration `DufetelleMath.MathematicalFinance.hasDerivAt_cirBochnerPriceShiftCoefficient_zero`
after `import DufetelleMath.MathematicalFinance.CIRBochnerCoefficientDerivative`. [Lean source](../DufetelleMath/MathematicalFinance/CIRBochnerCoefficientDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Price regularity of the heavy CIR rank-one flux

`dfm.finance.cir-heavy-rank-flux-orbit-regularity` · Level B · Certified

**Hypotheses.** The three heavy coefficient orbits are smooth in the bounded Bochner space. The light state orbit is smooth in the square-integrable Bochner energy space.

**Conclusion.** The normalized heavy rank-one flux pair has a smooth translation orbit of the same order in the heavy square-integrable pivot.

**Formal proof.** The gamma moments commute with the price translation of the light graph. The heavy normalized coefficients multiply their lifted moments through a bounded Bochner bilinear map, with a zero vertical component.

**Scope.** The result uses the two stationary CIR weights and the original gamma moments.

Lean declaration `DufetelleMath.MathematicalFinance.contDiff_cirBochnerHeavyRankFluxPairOrbit`
after `import DufetelleMath.MathematicalFinance.CIRHeavyRankFluxOrbit`. [Lean source](../DufetelleMath/MathematicalFinance/CIRHeavyRankFluxOrbit.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Price shift adjoint for the stationary CIR energy graph

`dfm.finance.cir-weighted-price-shift-adjoint` · Level B · Certified

**Hypotheses.** The gamma shape exceeds one, the rate is positive, and the stationary pivot uses either the light or the heavy energy weight.

**Conclusion.** The pivot mass composed with price translation equals the dual shift composed with the pivot mass. The dual shift precomposes tests with opposite translation and multiplication by the exact density ratio.

**Formal proof.** Translate in planar Lebesgue measure and transfer the density ratio to the test. A bounded price product rule and the vertical Hardy inequality ensure the shifted test remains in the closed energy graph.

**Scope.** The energy weight is stationary in the factor variable.

Lean declaration `DufetelleMath.MathematicalFinance.hilbertPivotMass_comp_cirPriceShift`
after `import DufetelleMath.MathematicalFinance.CIRPriceAdjointGraph`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPriceAdjointGraph.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Price-orbit regularity of the complete light CIR evolution

`dfm.finance.cir-full-light-price-orbit-regularity` · Level B · Certified

**Hypotheses.** Finite differentiability of the five bounded coefficient price orbits and the normalized forcing, plus invertibility of the complete light zero-trace operator at the origin.

**Conclusion.** The complete light solution orbit has the same price differentiability in its time graph.

**Formal proof.** The stationary gamma projection and its centered complement commute with the physical shift. Precompose the two shifted form classes, transport the dual load, and apply the smooth class evolution orbit theorem.

**Scope.** The base inverse and regularity of the coefficient and forcing paths are supplied.

Lean declaration `DufetelleMath.MathematicalFinance.contDiff_cirFullLightPhysicalEvolutionOrbit`
after `import DufetelleMath.MathematicalFinance.CIRFullLightOrbitRegularity`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFullLightOrbitRegularity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Principal CIR coercivity with the physical price test

`dfm.finance.cir-principal-physical-test-garding-budget` · Level B · Certified

**Hypotheses.** The gamma shape exceeds one. The stationary energy state is light and centered. Correlation is bounded in magnitude and its price transport coefficient has bounded first derivative.

**Conclusion.** The principal current paired with the actual weighted price and vertical derivatives retains the centered coercivity margin minus an explicit first-moment mass cost.

**Formal proof.** Split the price gradient into its centered part and its first-moment lift. Orthogonality removes the crossed diffusion term. Stationary gamma integration by parts turns the crossed covariance into a price transport of the first moment.

**Scope.** Additional flux-score and reaction terms enter the complete evolution energy estimate.

Lean declaration `DufetelleMath.MathematicalFinance.cirClosedPrincipalTransport_garding`
after `import DufetelleMath.MathematicalFinance.CIRStationaryEnergyBudgets`. [Lean source](../DufetelleMath/MathematicalFinance/CIRStationaryEnergyBudgets.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Probability-valued analytic perturbations of the compensated Gaussian branch

`dfm.finance.cir-compensated-probability-perturbed-markets` · Level B · Certified

**Hypotheses.** Positive variance below the compensated frozen cap, exponent b above one, gamma shape above one, positive rate, volatility of volatility and horizon, and integer jet order n at least two.

**Conclusion.** Every nonempty initial interval of the full horizon has a joint analytic market and coefficient realization with nonnegative total pivot traces at every date, in both weights and all bands. The state law starts at the price and gamma product and has mass one at each date. The state radius and strict coefficient margins are common to the intervals.

**Formal proof.** Choose the increment bound before fixing the state radius. Realize the two joint currents and the vertical field on the same total state. The negative part estimate uses one eighth of the original energy margin. Transport the sign from band zero by the physical compatibility relations. Apply the mass balance to the complete signed source.

**Scope.** The parameter neighborhood for the joint analytic map may depend on the interval. A path law and prices for the perturbed diffusion still require identification.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_probabilityPerturbedMarkets`
after `import DufetelleMath.MathematicalFinance.CIRProbabilityPerturbedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRProbabilityPerturbedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Probability-valued analytic perturbations of the stationary branch

`dfm.finance.cir-stationary-probability-perturbed-markets` · Level B · Certified

**Hypotheses.** Positive variance below the stationary local cap, b and gamma shape above one, positive rate, volatility of volatility and horizon, reference correlation bounded strictly below one in modulus and continuous in time at each price, with the indicated bounded price derivatives through order s+3 for s at least four.

**Conclusion.** There is a positive common duration for all shorter nonempty initial intervals. Each has an analytic perturbed market realization with the same state radius and coefficient margins, and nonnegative total densities at every date in both physical weights. The initial product law is preserved and all date marginals have mass one. The variance cutoff is independent of the requested jet order.

**Formal proof.** Impose the scalar jet tolerance before choosing the stationary duration, retain the center defect in the weak equation and apply the three-current energy estimate to the lifted total state. The signed flux balance preserves mass and the zero initial trace gives the reference product law.

**Scope.** The duration and the state radius can depend on the order. The cap uses the reference correlation and its first price derivative. The perturbed diffusion law and prices require further arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_probabilityPerturbedMarkets`
after `import DufetelleMath.MathematicalFinance.CIRProbabilityPerturbedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRProbabilityPerturbedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Published Heston inverse moment from the local CIR equation

`dfm.finance.heston-cir-actual-inverse-moment` · Level B · Certified

**Hypotheses.** The positive-horizon local Brownian CIR equation and the published deterministic entrance.

**Conclusion.** The factor stays positive and its terminal inverse moment is finite and at most fifty.

**Formal proof.** The actual stopped driver yields the weighted noise and its compensators. The real backward affine test has zero exponential drift, so exhaustion identifies the marginal Laplace transform.

**Scope.** The certificate concerns the scalar variance marginal and the published entrance.

Lean declaration `DufetelleMath.MathematicalFinance.integral_hestonFactor_inv_le_fifty_of_localIto`
after `import DufetelleMath.MathematicalFinance.HestonCIRActualInverseMoment`. [Lean source](../DufetelleMath/MathematicalFinance/HestonCIRActualInverseMoment.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Quadratic local criterion for absolute continuity of a weighted space-time occupation measure

`dfm.calibration.cir-density-criterion` · Level B · Certified

**Hypotheses.** A time-indexed probability kernel, a nonnegative integrable weight with interior spatial support after transformation and uniform energy estimates for the spatially smoothed densities.

**Conclusion.** The transformed weighted space-time measure is absolutely continuous with respect to Lebesgue measure.

**Formal proof.** Integrate the time derivative of the squared primitive, bound the squared densities by the coercive product, test open neighborhoods and apply regularity of finite measures.

**Scope.** Application to the CIR curve requires the energy fields and their spatial estimate.

Lean declaration `LSV.Calibration.CIR.InteriorDensity.estimate_ac`
after `import LSV.Calibration.CIR.InteriorEstimate`. [Lean source](../LSV/Calibration/CIR/InteriorEstimate.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Quadratic mean oscillation with spatially Lipschitz diffusion

`dfm.calibration.parabolic-bmo` · Level B · Certified

**Hypotheses.** A bounded spatially regularized solution with bounded divergence source on a unit backward cylinder. Diffusion is uniformly elliptic and Lipschitz in the space variable.

**Conclusion.** Every interior backward cylinder of radius at most one quarter admits a centering constant with a uniform quadratic mean oscillation bound for the spatial derivative.

**Formal proof.** Combine a weighted energy identity, iterated spatial differences, averaged gradients and freezing in the spatial variable.

**Scope.** The constant is uniform in the derivatives of the solution and of the source. It depends on the ellipticity and spatial Lipschitz bounds.

Lean declaration `LSV.Calibration.V5.Parabolic.bmo`
after `import LSV.Calibration.V5.MeanOscillation`. [Lean source](../LSV/Calibration/V5/MeanOscillation.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Quantitative CIR time inverse under fixed-pivot tail compensation

`dfm.finance.cir-moving-fixed-pivot-inverse` · Level B · Certified

**Hypotheses.** At either stationary weight, the compact-time form satisfies a Gårding estimate with an additional factor-tail cost. The nonnegative tilt speed is at least twice that cost.

**Conclusion.** Adding half the tilt speed times the factor-mass potential gives an invertible zero-trace evolution with an explicit graph-norm bound.

**Formal proof.** The quadratic potential is the squared factor-mass norm. Hardy bounds its operator norm on both energy graphs. Its contribution absorbs the factor-tail cost and the bounded-form Gårding inverse applies.

**Scope.** The estimate uses the supplied compact-time form budget and the factor-tail inequality for its uncompensated part.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirMovingTailClassEquiv`
after `import DufetelleMath.MathematicalFinance.CIRMovingTailInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMovingTailInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Quantitative Heston bidisk envelope from stochastic moments

`dfm.finance.heston-bidisk-moment-envelope` · Level B · Certified

**Hypotheses.** Two self-normalized score moments and the integrated variance exponential moment, with the published interpolation constants.

**Conclusion.** The averaged two-increment price is holomorphic in each parameter, and its modulus is strictly below sixteen for a Borel payoff bounded by 1.10.

**Formal proof.** Gaussian mixing, dyadic score tail bounds, three-factor Hölder and dominated holomorphic integration give the envelope.

**Scope.** The stochastic moment hypotheses are explicit inputs to the price theorem.

Lean declaration `DufetelleMath.MathematicalFinance.hestonAveragedBidiskPrice_analytic_and_bound`
after `import DufetelleMath.MathematicalFinance.HestonAveragedBidiskEnvelope`. [Lean source](../DufetelleMath/MathematicalFinance/HestonAveragedBidiskEnvelope.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Quantitative inverse of a compensated multi-strike put market

`dfm.finance.point-start-put-ribbon-inverse` · Level B · Certified

**Hypotheses.** The at-the-money block, compensated premium Schur block and late causal block are invertible. The market derivative at the centre is the stated triangular composition of these blocks. Its inverse and its local Lipschitz modulus satisfy the finite radius budget.

**Conclusion.** Market increments in the explicit open ball have an exact local C¹,¹ inverse. The bound controls the response of the inverse and the Lipschitz constant of its derivative.

**Formal proof.** Combine the two mixed-market block inverses and transfer the derivative Lipschitz budget through the reference inverse. Apply the quantitative preconditioned inverse theorem.

**Scope.** A specific stochastic market map must supply the derivative and Lipschitz estimates for the initial and late put curves.

Lean declaration `DufetelleMath.MathematicalFinance.exists_C11_putRibbonMarketInverse_of_blocks`
after `import DufetelleMath.MathematicalFinance.PutRibbonCalibration`. [Lean source](../DufetelleMath/MathematicalFinance/PutRibbonCalibration.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Quantitative scalar CIR marginal inverse

`dfm.finance.cir-scalar-marginal-inverse` · Level B · Certified

**Hypotheses.** The CIR shape exceeds one. A continuous scalar coefficient path has a positive principal lower bound and common cross-term and reaction budgets.

**Conclusion.** The scalar marginal equation on the factor-constant light energy graph has a bounded zero-trace inverse with an explicit horizon-dependent bound.

**Formal proof.** Gamma normalization identifies the marginal energy norm and pivot. The scalar weak form has a quantitative Gårding estimate after bounding the two cross terms by Young’s inequality.

**Scope.** This is the scalar diagonal block. A full marginal and centered solve additionally uses the evolution projection and the centered inverse.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirScalarMarginalClassEquiv`
after `import DufetelleMath.MathematicalFinance.CIRScalarMarginalInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRScalarMarginalInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Restoration of the physical variance on a realized curve

`dfm.calibration.physical-conditional` · Level B · Certified

**Hypotheses.** An Equation solution, the scale integrability condition (9) and a measurable family of observations with the prescribed laws almost everywhere in time.

**Conclusion.** The physical variance and restored denominator are integrable at almost every date. The denominator equals the conditional expectation given the price coordinate.

**Formal proof.** Use the cylinder moment of order h, disintegrate in time and apply Hölder and conditional expectation under the observed law.

**Scope.** The result applies to any realization and does not construct its driving noises.

Lean declaration `LSV.Calibration.V5.Equation.physical_conditional`
after `import LSV.Calibration.V5.Physical`. [Lean source](../LSV/Calibration/V5/Physical.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Restriction of the heavy CIR time evolution through divided tests

`dfm.finance.cir-heavy-restricted-evolution` · Level B · Certified

**Hypotheses.** The heavy evolution is solved on the closed CIR graph and the spatial forms and sources agree on compact tests after dividing the heavy test by its factor weight.

**Conclusion.** The restriction of the heavy state solves the light zero-trace equation with its own dual derivative.

**Formal proof.** Select a countable dense sequence of compact test jets. Use the exact mass pairing and reconstruction of the derivative from the restricted form and source.

**Scope.** The form and source pairing identities are hypotheses of the time evolution transfer.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirEvolution_restrict_heavy_of_spatial_tests`
after `import DufetelleMath.MathematicalFinance.CIRHeavyLightEvolutionTests`. [Lean source](../DufetelleMath/MathematicalFinance/CIRHeavyLightEvolutionTests.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Right derivative of the moving CIR marginal at zero tilt

`dfm.finance.cir-moving-marginal-zero-tilt-derivative` · Level B · Certified

**Hypotheses.** Original stationary gamma shape greater than one, positive rate, either stationary energy weight, and a state in the closed physical energy graph.

**Conclusion.** The marginal after inverse tilt has right derivative at zero equal to minus one half of the first factor moment. The whole price marginal has an operator-norm quadratic remainder. The tangent of a right differentiable moving-centered curve has initial price marginal equal to one half of the first factor moment of the initial state.

**Formal proof.** Bound the scalar exponential Taylor remainder on the nonnegative half-line, use the fourth gamma moment for its square-norm bound, and transfer through the bounded factor pairing.

**Scope.** The derivative is at zero tilt from nonnegative tilts and is measured in the price pivot norm.

Lean declaration `DufetelleMath.MathematicalFinance.hasDerivWithinAt_cirClosedEnergyMarginal_inverseTilt_zero`
after `import DufetelleMath.MathematicalFinance.CIRMovingMarginalTaylor`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMovingMarginalTaylor.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Rigidity of the conditional law and its mean from polarised covariance

`dfm.calibration.cir-covariance-rigidity` · Level B · Certified

**Hypotheses.** A probability on pairs (K,m) with K supported on the positive half-line, m its finite first moment, and an integrable barycentre. The diagonal tests of the mixed biased and ordinary draws agree with those of the product of their marginals for the specified smooth probes and their sums.

**Conclusion.** The probability is the point mass at its barycentre law and that law’s first moment.

**Formal proof.** Polarise and recover the measures on rational rectangles. Compare the two orientations using a bounded Radon–Nikodym derivative, prove independence and then zero variance under the mean-weighted law. Invert the size bias.

**Scope.** This is a pointwise consequence of the covariance identities. Applying it to a subsequential limit also requires proving those identities. A mass at zero is excluded.

Lean declaration `LSV.Calibration.CIR.Rigidity.point_mass`
after `import LSV.Calibration.CIR.RigidityState`. [Lean source](../LSV/Calibration/CIR/RigidityState.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Scalar CIR evolution inverse for the physical price envelope

`dfm.finance.cir-scalar-price-envelope-inverse` · Level B · Certified

**Hypotheses.** Continuous bounded price coefficient paths, a positive uniform lower bound on the principal coefficient, and uniform coefficient norms.

**Conclusion.** The induced zero-trace scalar marginal evolution operator is invertible.

**Formal proof.** Collect the principal, drift, score and reaction coefficients and apply the scalar Gårding inverse with the physical price budgets.

**Scope.** The price coefficient envelope is supplied.

Lean declaration `DufetelleMath.MathematicalFinance.isInvertible_cirCollectedScalarEvolution_of_priceEnvelope`
after `import DufetelleMath.MathematicalFinance.CIRCollectedScalarEvolutionInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCollectedScalarEvolutionInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Scalar and centered decomposition of the light CIR time graph

`dfm.finance.cir-light-scalar-centered-decomposition` · Level B · Certified · Definition

**Hypotheses.** The CIR shape exceeds one and the rate is positive. The light physical spatial graph uses the original stationary gamma factor law.

**Conclusion.** The full zero-trace time graph is continuously linearly equivalent to the product of the scalar marginal time graph and the original-gamma-centered time graph.

**Formal proof.** The scalar and centered projections and sections reconstruct both the state and dual load. The mass identities let each section and projection act on the two Bochner graph coordinates.

**Scope.** The decomposition is linear. Existence for a spatial form additionally requires its projected equation and the two diagonal inverse estimates.

Lean declaration `DufetelleMath.MathematicalFinance.cirLightTimeGraphScalarCenteredEquiv`
after `import DufetelleMath.MathematicalFinance.CIRLightComplementaryGraphs`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLightComplementaryGraphs.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Scalar and state-dependent two-weight fluxes at the stationary reference

`dfm.finance.cir-stationary-reference-sources` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, b ≥ 1, n ≥ 2, locally finite energy measures and nonnegative time horizons. The correlation is continuous in time at each price, with differentiable price jets below order s + 3 and a common bound M through s + 3, where s = n + 1.

**Conclusion.** The pure scalar and state-dependent contributions to both normalized fluxes are realized in the physical two-weight source space. The stationary score budget and |ξ √(a₀ rate/ν)| M work on every initial interval.

**Formal proof.** Extend the time argument by clamping, prove measurability of each price derivative, then use the stationary score formula. For pure terms tensor each scalar jet with the fixed square-root gamma vector at both weights and compute its exact norm. Apply the first-order operator and pair the two channels.

**Scope.** The result concerns the two types of terms for arbitrary independent scalar multipliers. Composition with moments and the nonlinear fixed point require further arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_referenceSources`
after `import DufetelleMath.MathematicalFinance.CIRReferenceSources`. [Lean source](../DufetelleMath/MathematicalFinance/CIRReferenceSources.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Scalar gamma moment jets with one additional square-time price derivative

`dfm.finance.cir-mixed-time-factor-moment-jet` · Level B · Certified

**Hypotheses.** Original gamma factor, compatible strong price derivatives in the zero-trace evolution graph, and square-integrable factor profiles matched through the normalized horizontal gradient.

**Conclusion.** The moment has a continuous price jet and one additional square-time price derivative, with explicit gamma-profile norm bounds and zero initial trace.

**Formal proof.** The strong price derivatives give the lower weak tests, and pairing the highest horizontal energy coordinate gives the remaining derivative. Apply completeness of the mixed scalar graph.

**Scope.** The estimate takes the strong state price jet at a specific price weight as input.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirFactorMomentTimeJet`
after `import DufetelleMath.MathematicalFinance.CIRFactorMomentTimeJet`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFactorMomentTimeJet.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Scalar market equation for the perturbed Gaussian reference

`dfm.finance.cir-compensated-marginal-perturbed-markets` · Level B · Certified

**Hypotheses.** The hypotheses of the compensated perturbed forward equation on the full horizon, with the same positive cap and any order n at least two.

**Conclusion.** At every date, the actual log-price marginal of the perturbed state satisfies the integrated scalar Fokker–Planck equation with the prescribed variance a(1+h). The joint equation, the initial product law and the analytic state are preserved.

**Formal proof.** Majorize the compactly truncated generator by the sum of absolute coefficients times the common derivative bound. Integrate first against the state, then against time using the kernel representation. Pass to the limit at every date and apply the marked variance identity.

**Scope.** Only the scalar equation for the actual price marginal is asserted here. The law of the whole path and its pricing consequences require separate arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_marginalPerturbedMarkets`
after `import DufetelleMath.MathematicalFinance.CIRMarginalPerturbedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMarginalPerturbedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Scalar market equation under perturbations of the stationary reference

`dfm.finance.cir-stationary-marginal-perturbed-markets` · Level B · Certified

**Hypotheses.** The hypotheses of the pointwise stationary perturbed forward equation, with order s at least four, pointwise continuity in time and the same order-independent cap.

**Conclusion.** On each initial interval of the common local duration the marginal of the analytic state solves the scalar forward equation for the original market input. The projection holds with the actual perturbed variance, including price-dependent factor multipliers.

**Formal proof.** Use the spatial cutoff limit with the measurable generator. The space-time coefficient bound controls the time primitive on every shorter interval. Test the marked projection with the compact log-price derivative and push the price coordinate forward.

**Scope.** The local duration can depend on the order. The scalar weak equation alone does not determine the path-dependent prices.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_marginalPerturbedMarkets`
after `import DufetelleMath.MathematicalFinance.CIRMarginalPerturbedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMarginalPerturbedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Scalar multiplication of a physical two-weight CIR energy jet

`dfm.finance.cir-physical-two-weight-product` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, nonnegative horizon, locally finite CIR energy measures, order n ≥ 2, a paired energy state of order n and a uniform scalar multiplier of order s = n + 1.

**Conclusion.** The product of the scalar multiplier and √y times the state has weak price jets through s + 1 at the light weight and s at the heavy weight. The estimates use the original scalar and paired energy norms and constants independent of the center and horizon. All common orders agree after restriction of the factor weight.

**Formal proof.** Use the physical pair agreement to read the low light coordinates from the continuous heavy pivot with operator norm at most one. Prove that restriction commutes with the square-root and horizontal observations. Apply the mixed product theorem to the compatible representatives of the actual scalar and energy jets.

**Scope.** The result constructs the product in factor-valued sections. The two normalized source fluxes also involve price differentiation and the model coefficients.

Lean declaration `DufetelleMath.MathematicalFinance.cirPairedEnergyJet_scalarProduct`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalFibreProduct`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalFibreProduct.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Scalar original-gamma moment jet of the weak CIR price graph

`dfm.finance.cir-physical-weak-gamma-moment-jet` · Level B · Certified

**Hypotheses.** A compatible finite physical price jet at a fixed localization weight on a positive time interval, with square-integrable matched gamma profiles.

**Conclusion.** Its original-gamma moments assemble into the complete scalar price and time graph with an additional square-time horizontal energy coordinate and an explicit budget.

**Formal proof.** Use compact gamma tensor tests and remove the cutoff in the gamma square norm. Transfer weak tests to the continuous traces and assemble with the top order from horizontal energy.

**Scope.** The estimate constructs the jet at each fixed localization weight.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirTimeEnergyScalarMomentJet`
after `import DufetelleMath.MathematicalFinance.CIRTimeEnergyScalarMomentJet`. [Lean source](../DufetelleMath/MathematicalFinance/CIRTimeEnergyScalarMomentJet.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Scalar price jets of CIR moments with variable gamma profiles

`dfm.finance.cir-variable-gamma-scalar-moment-jet` · Level B · Certified

**Hypotheses.** Compatible local physical price jet, a time-continuous square-integrable gamma profile with bounded time class, and a matched horizontal profile.

**Conclusion.** The projected moment is a mixed scalar price jet with continuous lower traces and a bounded highest square-time price derivative.

**Formal proof.** Joint weak tests pass to the varying profile on a common full-measure set in time. The matched horizontal coordinate supplies the last weak derivative.

**Scope.** The physical jet and profile identities are inputs.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirVariableGammaScalarMomentJet`
after `import DufetelleMath.MathematicalFinance.CIRVariableGammaScalarMomentJet`. [Lean source](../DufetelleMath/MathematicalFinance/CIRVariableGammaScalarMomentJet.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Scalar projection of the light CIR evolution for continuous price paths

`dfm.finance.cir-marginal-projection-continuous-price-coefficients` · Level B · Certified

**Hypotheses.** The CIR shape is greater than one and the gamma rate is positive. The five bounded physical coefficients are lifted from continuous paths of price fields.

**Conclusion.** The marginal projection of the full light weak operator is exactly the scalar zero-trace evolution with the collected physical price coefficients.

**Formal proof.** The almost-everywhere physical representative of each lifted coefficient agrees with its scalar field. The collected scalar coefficient path therefore gives the form in the exact marginal projection identity.

**Scope.** The operator identity is for the stationary light weight.

Lean declaration `DufetelleMath.MathematicalFinance.cirFullLightEvolution_project_of_pricePaths`
after `import DufetelleMath.MathematicalFinance.CIRLightProjectionFromPricePaths`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLightProjectionFromPricePaths.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Selection of a quadratic family before imposing the inverse moment condition

`dfm.calibration.cir-regular-family` · Level B · Certified

**Hypotheses.** Spatially Lipschitz target and correlation under the market bounds, finite initial exponential price and second factor moments, nonnegative initial factor. Fix p above two and a sufficiently large integer time power.

**Conclusion.** Select weak calibrated solutions for the one-sided spatial averages of the target. For every common constant in (M), the family of energies is bounded if (M) holds.

**Formal proof.** The derivative of the Steklov average is a Lipschitz difference quotient. Apply the weak price energy theorem with the original coefficient bounds.

**Scope.** The inverse moment condition remains an assumption. The law at the original target requires passage to the limit.

Lean declaration `LSV.Calibration.CIR.Regularization.select`
after `import LSV.Calibration.CIR.RegularFamily`. [Lean source](../LSV/Calibration/CIR/RegularFamily.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Sharp expected integrated diffusion cost of a reciprocal CIR factor

`dfm.calibration.cir-reciprocal-energy` · Level B · Certified

**Hypotheses.** Selected V5 CIR loading solution with positive reciprocal loading and deterministic strictly positive initial factor.

**Conclusion.** The time integral of the squared reciprocal diffusion coefficient is pathwise finite, and integrable exactly for CIR index above three.

**Formal proof.** Compute the factor transition via exponential probes, apply the sharp Mellin criterion and the uniform Laplace integral estimate, then use Fubini in both directions.

**Scope.** The statement tests the diffusion integral itself. It does not assert an Ito transformation of the path law.

Lean declaration `LSV.Calibration.CIR.Loading.expected_energy`
after `import LSV.Calibration.CIR.LoadingBracket`. [Lean source](../LSV/Calibration/CIR/LoadingBracket.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Short-time analytic fixed point for the normalized stationary CIR source

`dfm.finance.cir-stationary-source-branch` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate and ξ, b > 1, positive horizon, s ≥ 4, and positive variance below the stationary pointwise inverse cutoff. The correlation is continuous in time at each price, has absolute value at most r < 1 and has bounded price derivatives through order s + 3.

**Conclusion.** There exists a positive time τ no larger than the horizon such that on every positive initial interval up to τ the normalized source equation has an analytic branch in the scalar market algebra. The two-weight energy state is unique in a fixed closed ball. The radii are common to these intervals and the variance restriction is independent of s.

**Formal proof.** Choose the radii using the moment, source and inverse bounds before choosing τ. The unit profile realizes the physical stationary center. Its source norm is bounded by a constant times the square root of the duration, so the preconditioned forcing fits the common radius on all shorter intervals. The quadratic system gives the positive relative multiplier profiles and state uniqueness.

**Scope.** The result concerns the normalized fixed point, with the variance scale assumed below the inverse cutoff. Positivity of the full density, the distributional equation, probability and pricing conclusions require further arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_physicalSourceBranch`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalSourceBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalSourceBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Short-time price jets of the stationary CIR reference defect

`dfm.finance.cir-stationary-center-defect-price-jets` · Level B · Certified

**Hypotheses.** Continuous scalar reference currents whose price translates form a finitely differentiable path in the continuous-time price pivot.

**Conclusion.** At every prescribed price order and both stationary weights, the normalized defect inherits the square-root duration factor and uniform gamma lift bound.

**Formal proof.** The rank-one tensor lift commutes with price translation. A fixed bounded linear map then preserves differentiation, and the continuous-time inclusion contributes the square-root duration factor.

**Scope.** The differentiable price path of the scalar reference currents is supplied.

Lean declaration `DufetelleMath.MathematicalFinance.norm_iteratedDeriv_cirStationaryCenterFluxPair_time_le`
after `import DufetelleMath.MathematicalFinance.CIRStationaryCenterFluxPriceJets`. [Lean source](../DufetelleMath/MathematicalFinance/CIRStationaryCenterFluxPriceJets.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Short-time stationary CIR fixed point on the weak Sobolev market domain

`dfm.finance.cir-stationary-weak-market-branch` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate and ξ, b > 1, positive horizon, s ≥ 4, and positive variance below the stationary pointwise inverse cutoff. The correlation is continuous in time at each price, has absolute value at most r < 1 and has bounded price derivatives through order s + 3.

**Conclusion.** There is a positive time cutoff within the horizon and common positive state and market radii on every shorter positive initial interval. On continuous time paths of W^{s+2,∞} shocks the normalized fixed point is analytic and locally unique, with a bounded derivative and quadratic and two-point remainder estimates near zero. The variance cutoff is unchanged.

**Formal proof.** Use the closed weak derivative graph in the finite product of L-infinity spaces. Continuous representatives through order s + 1 supply the needed time-dependent scalar jet without imposing classical regularity at the highest order. Pull back the short-time branch through the resulting bounded linear map.

**Scope.** The result concerns the normalized fixed point, with the variance scale assumed below the inverse cutoff. Positivity of the full density, the distributional equation, probability and pricing conclusions require further arguments.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_weakMarketBranch`
after `import DufetelleMath.MathematicalFinance.CIRWeakMarketBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRWeakMarketBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Signed energy estimate for the limiting CIR gradients

`dfm.calibration.cir-signed-energy` · Level B · Certified

**Hypotheses.** A limit of the plain finite-rank construction under (T), spatial correlation control, a drift upper bound for the barrier and a positive coercivity margin.

**Conclusion.** For arbitrarily small positive slack there are weak gradients of both physical roots. Their total weighted cost times the margin is bounded by the fixed costs, a first moment and the signed temporal pairing with log M.

**Formal proof.** Integrate (6.2) with the signed source up to the terminal date. Identify the weak limit of the rank logarithms by a quadratic bound and almost everywhere convergence. Extract both gradients from the tail spending bound.

**Scope.** The bound keeps the integral of the spatial score and the first moment explicit. Uniformity over smooth targets requires controlling those terms and the signed pairing.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.signed_energy`
after `import LSV.Calibration.CIR.SignedInequality`. [Lean source](../LSV/Calibration/CIR/SignedInequality.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Signed entropy inequality for unweighted CIR calibration

`dfm.calibration.cir-signed-budget` · Level B · Certified

**Hypotheses.** Plain reconstruction, Lipschitz correlation, power at least two, a uniform upper bound for the barrier drift and the scalar section conditions.

**Conclusion.** Inequality (6.2) holds with constants independent of the reaction, admitting both the spatial flux and time score representations.

**Formal proof.** Differentiate the correlated flux weakly, integrate against the inverse square root of the mean and absorb the resulting terms by the Fisher information.

**Scope.** The signed term still needs a bound to obtain uniform control.

Lean declaration `LSV.Calibration.CIR.Stage.signed_budget`
after `import LSV.Calibration.CIR.SignedBudget`. [Lean source](../LSV/Calibration/CIR/SignedBudget.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Signed light divergence of the unit state, perturbation and projected rank

`dfm.finance.cir-light-flux-decomposition` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate and time, scalar order at least two, bounded price jets, marginal and factor trace identities, and paired pure, product and rank sources with the signed summation identity.

**Conclusion.** At each localization center and almost every date the light flux equals the negative sum of the reference pair, the local increment on the total state and the projected rank current. The identity holds for all representatives of the prescribed classes.

**Formal proof.** Recover the first price derivative of the continuous scalar trace by integration on the price line, identify the two Bochner coordinates, and lift the marginal and factor observations. Combine the pure, product and projected rank identities in the light pivot.

**Scope.** The statement concerns an observed signed load. The local energy margin is checked separately.

Lean declaration `DufetelleMath.MathematicalFinance.cirLightFluxDecomposition_ae`
after `import DufetelleMath.MathematicalFinance.CIRLightFluxDecomposition`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLightFluxDecomposition.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Signed path prices on the compensated CIR market branch

`dfm.finance.cir-compensated-expected-branch` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one, positive variance below the compensated cap, finite jet index n ≥ 2.

**Conclusion.** One law per market prices every ordered finite product of signed Borel observations essentially bounded on the light pivot. The path expectation is real analytic on the open ball. Its derivative is the marked adjoint. For a common directional disc of radius r and price bound P at the given market and grid, the remainder on the closed half-ball is at most 2P times the squared market norm divided by r squared.

**Formal proof.** Represent signed histories by pivot densities, use kernel composition and identify the physical terminal functional. Choose a continuous realization for each market independently of the observations. Local equality transfers the adjoint, then Cauchy estimates give the remainder.

**Scope.** The full horizon is allowed. The radius in the remainder estimate may depend on the observations and the market. Boundary nonattainment and uniqueness in law are separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_expectedBranch`
after `import DufetelleMath.MathematicalFinance.CIRExpectedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRExpectedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Signed path prices on the stationary CIR market branch

`dfm.finance.cir-stationary-expected-branch` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one and positive variance below the stationary cap. Order s ≥ 4, pointwise time continuity of correlation, strict uniform bound below one in absolute value and bounded price derivatives through order s+3.

**Conclusion.** One law per market prices every ordered finite product of signed Borel observations essentially bounded on the light pivot. The path expectation is real analytic on the open ball. Its derivative is the marked adjoint. For a common directional disc of radius r and price bound P at the given market and grid, the remainder on the closed half-ball is at most 2P times the squared market norm divided by r squared.

**Formal proof.** Represent signed histories by pivot densities, use kernel composition and identify the physical terminal functional. Choose a continuous realization for each market independently of the observations. Local equality transfers the adjoint, then Cauchy estimates give the remainder.

**Scope.** The duration and market radius may depend on the order. The variance cap remains unchanged. Boundary nonattainment and uniqueness in law are separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_expectedBranch`
after `import DufetelleMath.MathematicalFinance.CIRExpectedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRExpectedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Signed unweighted CIR price contribution under (T)

`dfm.calibration.cir-plain-price` · Level B · Certified

**Hypotheses.** The scalar price equation and time score condition (T), followed by an arbitrary plain finite-rank reconstruction.

**Conclusion.** The integrated price term is minus half the mean of aX plus the mean of B log M, simultaneously for all ranks at almost every date.

**Formal proof.** The first integration by parts identifies the logarithmic mean correction. The second uses the section derivative of qJ and integrable products at infinity.

**Scope.** The factor and correlation terms require separate estimates.

Lean declaration `LSV.Calibration.CIR.Score.TimeScore.price`
after `import LSV.Calibration.CIR.TimePrice`. [Lean source](../LSV/Calibration/CIR/TimePrice.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Signed weak equation for adjacent CIR layers in each logarithmic bin

`dfm.calibration.cir-dynamic-increment` · Level B · Certified

**Hypotheses.** The quotient of (10.2) is integrable. The differentiable test has bounded spatial support, bounded derivatives and zero time endpoints on an interior slab.

**Conclusion.** The signed weak pairing of the density, flux and source increments of (10.11)–(10.13) is integrable and vanishes.

**Formal proof.** Differentiate both coefficients on the canonical sections. Establish integrability before collecting the two cross terms and subtract the two localized identities.

**Scope.** The test has spatial cutoff and the time interval stays away from zero.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.adjacent_balance`
after `import LSV.Calibration.CIR.DynamicIncrement`. [Lean source](../LSV/Calibration/CIR/DynamicIncrement.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Simultaneous narrow convergence on the closed half-plane

`dfm.calibration.cir-narrow-limit` · Level B · Certified

**Hypotheses.** A common countable separating test core and a sequence from either uniform estimate.

**Conclusion.** One strict subsequence converges at every date to a narrowly continuous curve on the closed half-plane with the initial joint law and prescribed price marginals.

**Formal proof.** Use tightness, the rank-dependent penalty error and Lipschitz bounds for each corrected moment. Extract at rational times, then use separation on a compact set of laws.

**Scope.** Narrow convergence does not itself identify the calibrated flux.

Lean declaration `LSV.Calibration.CIR.Sequence.narrow_limit`
after `import LSV.Calibration.CIR.Extraction`. [Lean source](../LSV/Calibration/CIR/Extraction.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Smooth approximation of the target logarithm (Lemma 7)

`dfm.calibration.cir-log-approximation` · Level B · Certified

**Hypotheses.** Smooth positive density q, continuous flux G with q_t = G_x, a positive-time weight and a common weighted integral bound on a continuous majorant of q, q |q_x/q|^N and q |G/q|^N, for integer N at least 4P and P > 2.

**Conclusion.** A smooth b at each resolution l in (0,1] satisfies |log q - b| ≤ 2l. The weighted Pth moments of the price derivative of the error and of l times the time derivative of b are uniformly bounded.

**Formal proof.** Retain only large increments of logarithms of successive spatial averages with a smooth cutoff. Four interval cells control the average relative to the local mass. Large increments force high score costs, which sum over the active levels.

**Scope.** The moment bound must be uniform over the price flows under consideration. This is a scalar estimate and does not assume or establish the joint inverse-moment bound (M).

Lean declaration `LSV.Calibration.CIR.LogApprox.lemma_seven`
after `import LSV.Calibration.CIR.LogApproximation`. [Lean source](../LSV/Calibration/CIR/LogApproximation.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Smooth interior approximation in the CIR factor energy

`dfm.finance.cir-factor-cutoff-energy` · Level B · Certified

**Hypotheses.** The gamma shape exceeds one and its rate is positive. The cutoff uses a positive lower length scale and its reciprocal upper scale.

**Conclusion.** The vertical derivative energy of a lifted price test tends to zero as the factor cutoffs are removed, for both the original and the heavier gamma weight.

**Formal proof.** The lower strip uses the gamma cutoff estimate at order epsilon to the power of the shape minus one. The upper strip is controlled by the reciprocal derivative bound and finite gamma moments. The tensor integral factors into a price integral times the factor energy.

**Scope.** The estimate gives the constant-in-factor test directions for the physical domain. General test density and coefficient-dependent energy estimates require additional arguments.

Lean declaration `DufetelleMath.MathematicalFinance.tendsto_cirCompactCutoff_tensor_derivative_energy`
after `import DufetelleMath.MathematicalFinance.CIRGammaEnergyCutoffs`. [Lean source](../DufetelleMath/MathematicalFinance/CIRGammaEnergyCutoffs.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Smooth superlinear CIR potential from a first moment

`dfm.calibration.cir-plain-potential` · Level B · Certified

**Hypotheses.** A probability measure on the closed half-plane with integrable second coordinate.

**Conclusion.** There is a smooth superlinear potential with expectation at most two plus the initial first moment, logarithmic slope bound, bounded rescaled curvature and bounded-above CIR generator for every positive parameter triple.

**Formal proof.** Choose separated cutoffs by dominated convergence. Integrate a locally finite sum of smooth transitions and use disjointness of their derivative supports.

**Scope.** The construction depends on the initial law and has no uniform polynomial growth from below of degree greater than one.

Lean declaration `LSV.Calibration.CIR.plain_potential`
after `import LSV.Calibration.CIR.Plain`. [Lean source](../LSV/Calibration/CIR/Plain.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Sobolev market paths for the compensated Gaussian CIR fixed point

`dfm.finance.cir-compensated-weak-market-branch` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate and volatility parameter ξ, b > 1, positive finite horizon, a positive reference variance below the compensated inverse cutoff, and physical order n ≥ 2 with s = n + 1.

**Conclusion.** The normalized fixed point has an analytic, locally unique two-weight state for continuous time paths of W^{s+2,∞} market shocks. A common positive market radius works on every positive initial interval. The state has a bounded Fréchet derivative at zero with quadratic and two-point remainder estimates on a smaller ball.

**Formal proof.** Represent the weak jet by its continuous derivatives through order s + 1 and bound its scalar algebra norm by a constant monotone in the duration. Precompose the compensated source branch with this bounded linear map and use analytic remainder estimates.

**Scope.** The result is a fixed point in the normalized source spaces. The distributional cancellation of the compensated center, positivity of the full density and identification of a calibrated probability law are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_weakMarketBranch`
after `import DufetelleMath.MathematicalFinance.CIRWeakMarketBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRWeakMarketBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Space-time action of six measurable frozen CIR fields

`dfm.finance.cir-measurable-pivot-action` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, a fixed band and either energy weight. The six fields admit jointly measurable representatives at each date and satisfy common essential bounds on the time interval.

**Conclusion.** The local forms define a bounded operator from time L² energy states to the time L² dual. Its value on each state agrees almost everywhere with the corresponding pointwise action.

**Formal proof.** Integrate measurable scalar evaluations of the CIR form. Use a countable separating family on the Hilbert dual and prove measurability after evaluation on Bochner states. The spatial form estimate bounds the resulting action.

**Scope.** This construction does not by itself imply a Gårding estimate or positivity of the evolution.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirMeasurablePivotAction`
after `import DufetelleMath.MathematicalFinance.CIRMeasurablePivotAction`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMeasurablePivotAction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Spatial and thermal derivatives of the normalized CIR partition

`dfm.calibration.cir-partition-derivatives` · Level B · Certified

**Hypotheses.** A finite family of smooth compact ambient tests, either weight, positive temperature and a potential admissible for the normalization.

**Conclusion.** The price derivative, second price derivative and entropy vary continuously with temperature, dual vector and price. Differentiating a temperature path gives minus the temperature derivative times entropy.

**Formal proof.** Squeeze slopes by two supporting planes. Move the threshold by half the local gap to dominate inverse powers of the weight and differentiate the normalized averages.

**Scope.** All differentiability statements are at positive temperature. No uniform bound as the rank increases is asserted.

Lean declaration `LSV.Calibration.CIR.Stage.regularity`
after `import LSV.Calibration.CIR.Curvature`. [Lean source](../LSV/Calibration/CIR/Curvature.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Spatial derivative of the CIR price flux from a distributional time score

`dfm.calibration.cir-time-score` · Level B · Certified

**Hypotheses.** A scalar price equation under ellipticity and uniform spatial Lipschitz bounds, and a measurable time score B satisfying the weak tensor test equation and the time-weighted quadratic budget (T).

**Conclusion.** On a common full-measure set of dates qJ has weak spatial derivative 2qB.

**Formal proof.** Test the scalar equation in time, identify the two distributional pairings, then pass from testwise statements to all scalar tests by separability.

**Scope.** The temporal score is a hypothesis here. The spatial price assumptions alone need not supply it.

Lean declaration `LSV.Calibration.CIR.Score.TimeScore.flux_derivative`
after `import LSV.Calibration.CIR.TimeDerivative`. [Lean source](../LSV/Calibration/CIR/TimeDerivative.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Square-integrable normalized CIR moment on a unit price band

`dfm.finance.cir-bochner-normalized-moment-band` · Level B · Certified

**Hypotheses.** The CIR gamma shape is greater than one and its rate is positive. The state belongs to the physical square-integrable time energy class.

**Conclusion.** The normalized gamma moment on a unit price band lies in the square-integrable time space of continuous price functions, with a bound uniform in band location and factor weight.

**Formal proof.** The spatial band observation is bounded in the weighted closed energy graph. Its Bochner lift preserves its norm bound and agrees almost everywhere with the physical moment.

**Scope.** The result uses the stationary gamma law and controls the observation in square-integrable time.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirBochnerNormalizedMomentBandOperator`
after `import DufetelleMath.MathematicalFinance.CIRBochnerMomentBandOperator`. [Lean source](../DufetelleMath/MathematicalFinance/CIRBochnerMomentBandOperator.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Square-root factor observation in the CIR price Sobolev graph

`dfm.finance.cir-square-root-fibre-price-sobolev` · Level B · Certified · Definition

**Hypotheses.** Fixed stationary gamma parameters and either stationary factor weight in the closed price-factor energy graph.

**Conclusion.** The factor-valued sections of √y times the state and √y times its price derivative form the value and weak derivative of a bounded Hilbert-valued price Sobolev observation.

**Formal proof.** Identify the two sections on the smooth compact core through Fubini and the one-dimensional price derivative. The Hardy multiplier and the horizontal energy coordinate are bounded, so the closed price Sobolev graph gives the result on the whole energy space.

**Scope.** The observation applies to the stationary weighted energy graph.

Lean declaration `DufetelleMath.MathematicalFinance.cirSquareRootFibrePriceGraphMap`
after `import DufetelleMath.MathematicalFinance.CIRSquareRootFibrePriceGraph`. [Lean source](../DufetelleMath/MathematicalFinance/CIRSquareRootFibrePriceGraph.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Square-root time bound for the stationary two-weight source at the center

`dfm.finance.cir-stationary-center-bound` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, nonnegative horizons and locally finite energy measures. The stationary reference has b ≥ 1. The correlation is continuous in time at each price, with spatial derivatives through n + 4 bounded by M.

**Conclusion.** There exist a constant unit scalar jet and a realization of the pure price and covariance source at that pair of units. Its full paired flux norm is at most the stationary center budget times √T, with a budget independent of T and the reference horizon.

**Formal proof.** Identify each scalar coordinate by the order-zero trace and compute the time L² bound for the constant field. Propagate that bound through the gamma fibre and the first-order fluxes. The heavy order-zero observations identify any realization by uniqueness of the weak derivatives.

**Scope.** The estimate concerns the normalized pure source at the stationary reference. It does not assert existence of a nonlinear solution.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_exists_pureCenter`
after `import DufetelleMath.MathematicalFinance.CIRStationaryCenterPureSource`. [Lean source](../DufetelleMath/MathematicalFinance/CIRStationaryCenterPureSource.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Stationary CIR Gårding forms for the normalized initial price

`dfm.finance.cir-stationary-initial-price-garding` · Level B · Certified

**Hypotheses.** The physical gamma parameters, a uniformly controlled correlation path and small constant variance within the common cap.

**Conclusion.** The normalized stationary price gives the centered light and both local physical Gårding estimates.

**Formal proof.** The normalized density has the original logarithmic derivative. Canonical contractive lifts retain the bounded price representatives in either physical energy weight.

**Scope.** The estimate applies to the order-zero forms at the stationary reference.

Lean declaration `DufetelleMath.MathematicalFinance.cirStationaryInitialPriceGarding`
after `import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceGarding`. [Lean source](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPriceGarding.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Stochastic-exponential moments from factorial occupation

`dfm.finance.occupation-stochastic-exponential-moments` · Level B · Certified

**Hypotheses.** A single nonnegative occupation controls the magnitude of the drift and the quadratic variation, and has a factorial moment bound. The stated doubled exponential has expectation at most one and the occupation test fits within the geometric radius.

**Conclusion.** Positive and inverse moments of the multiplier are integrable with the explicit reciprocal square-root bound.

**Formal proof.** Use the factorial budget to sum the exponential series. Factor the stochastic exponential and apply Cauchy–Schwarz using its doubled normalization.

**Scope.** Derivation of the stopped variation equation and the normalization for a given stochastic model is a separate obligation.

Lean declaration `DufetelleMath.Probability.integral_stochasticExponential_le_of_factorial_occupation`
after `import Foundations.Probability.OccupationStochasticExponential`. [Lean source](../Foundations/Probability/OccupationStochasticExponential.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Strict positivity for the perturbed CIR factor with a gamma entrance

`dfm.finance.perturbed-cir-gamma-entrance-positive-factor` · Level B · Certified

**Hypotheses.** An existing continuous local Brownian factor with gamma entrance, strict Feller margin, and small bounded drift and diffusion perturbations.

**Conclusion.** Almost every path remains strictly positive at every date of the finite horizon.

**Formal proof.** Construct bounded data at interval exits, control discounted compact inverse-power tests by the gamma initial moment, and exhaust the positive domain.

**Scope.** Existence of the local Brownian factor is an input.

Lean declaration `DufetelleMath.MathematicalFinance.exists_perturbedCIRGammaEntrance_radius_of_strictFeller`
after `import DufetelleMath.MathematicalFinance.PerturbedCIRGammaEntrancePositivity`. [Lean source](../DufetelleMath/MathematicalFinance/PerturbedCIRGammaEntrancePositivity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Strong CIR calibration by the direct moment criterion

`dfm.calibration.cir-direct-criterion` · Level B · Certified

**Hypotheses.** Lipschitz target and spatially Lipschitz correlation, finite initial price expectation and nonnegative initial variance with finite b-moment for b>1, ν>1 and 1/b+1/ν<1.

**Conclusion.** A calibrated weak solution satisfies the unweighted strip dissipation and admits a strong realization and uniqueness for the prescribed mean.

**Formal proof.** Use the Mellin bound, a shifted power potential, conditional Jensen and the centred derivative estimate (83) to absorb the signed term in (44).

**Scope.** No conclusion at equality or for uniqueness between distinct conditional means.

Lean declaration `LSV.Calibration.CIR.Extension.corollary_two`
after `import LSV.Calibration.CIR.DirectCriterion`. [Lean source](../LSV/Calibration/CIR/DirectCriterion.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong CIR calibration under the time score condition

`dfm.calibration.cir-strong-time-score` · Level B · Certified

**Hypotheses.** The bounded elliptic local variance and the correlation are Lipschitz in price, the correlation is uniformly subcritical, the scalar law satisfies (T), the initial price and nonnegative factor are integrable.

**Conclusion.** One calibrated path law has both unweighted root energies and admits a strong realization in every admissible convention. Copies with this law and common inputs coincide.

**Formal proof.** Control compensated price increments by the horizontal energy and the endpoint loss by the vertical energy. Apply the band estimate and the measurable realization theorem.

**Scope.** The uniqueness statement fixes the joint law. The price-first convention requires a time-only correlation.

Lean declaration `LSV.Calibration.CIR.strong_time_score`
after `import LSV.Calibration.CIR.StrongTimeScore`. [Lean source](../LSV/Calibration/CIR/StrongTimeScore.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong CIR calibration with a first moment above the improved spatial threshold

`dfm.calibration.cir-sharp-holder` · Level B · Certified

**Hypotheses.** The market assumptions (H), (R) and (R′), integrable initial asset, nonnegative integrable initial factor and spatial derivative of the target uniformly Hölder of order s with 1/(2+ν) < s < 1.

**Conclusion.** A calibrated weak solution satisfies the strip dissipation bound and has strong realizations and uniqueness for the same conditional mean under each applicable noise convention.

**Formal proof.** Apply simultaneous weighted flux bounds, the exact marginal estimate for small factors and the two-scale summation of Proposition 3, then absorb the signed term before taking the limit.

**Scope.** Strict exponent threshold. No uniqueness for distinct conditional mean fields is asserted.

Lean declaration `LSV.Calibration.CIR.Extension.theorem_two_ii`
after `import LSV.Calibration.CIR.GainExistence`. [Lean source](../LSV/Calibration/CIR/GainExistence.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong CIR realization under either derivative bound of Corollary 1

`dfm.calibration.cir-strong-regular` · Level B · Certified

**Hypotheses.** Lipschitz correlation in price, integrable initial asset, nonnegative integrable initial factor and either of the two weak derivative bounds on the target.

**Conclusion.** A calibrated law satisfies (1.4) and admits strong realization in both admissible noise conventions.

**Formal proof.** Apply Lemma 3 to the canonical law and Theorem 2(i) to the resulting score.

**Scope.** The price-driven convention requires time-only correlation. Uniqueness concerns two copies of the chosen law.

Lean declaration `LSV.Calibration.CIR.strong_regular`
after `import LSV.Calibration.CIR.Corollary`. [Lean source](../LSV/Calibration/CIR/Corollary.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong CIR realization with conditional dispersion

`dfm.calibration.cir-dynamic-dispersion` · Level B · Certified

**Hypotheses.** An elliptic spatially Lipschitz target, spatially Lipschitz correlation separated from ±1, integrable initial price, nonnegative initial variance with finite second moment, (M) with exponent above one and (10.16) on the selected family.

**Conclusion.** The regularized energies are uniformly bounded. The limiting calibrated solution admits a strong realization under either applicable noise convention.

**Formal proof.** The first flux gains a square root of the truncated mass. This lowers the localization cost to the square root of the band level. The fourth score moment controls the regular term.

**Scope.** Both uniform conditions concern the same selected approximations. The comparison here fixes the selected law.

Lean declaration `LSV.Calibration.CIR.Regularization.theorem_four_dispersion`
after `import LSV.Calibration.CIR.TheoremDispersion`. [Lean source](../LSV/Calibration/CIR/TheoremDispersion.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong calibrated CIR realization under a spatial second derivative bound

`dfm.calibration.cir-strong-second` · Level B · Certified

**Hypotheses.** Market with spatially Lipschitz correlation, bounded weak second derivative of the local variance in price, integrable initial asset and nonnegative integrable initial factor.

**Conclusion.** A calibrated law satisfies the unweighted strip estimates and has a strong realization in every admissible convention.

**Formal proof.** Derive the temporal score for the canonical price curve and apply the first case of Theorem 2.

**Scope.** Uniqueness is for two realizations of the selected law.

Lean declaration `LSV.Calibration.CIR.strong_second`
after `import LSV.Calibration.CIR.StrongSecond`. [Lean source](../LSV/Calibration/CIR/StrongSecond.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong calibration for a spatially Hölder variance derivative

`dfm.calibration.cir-strong-holder` · Level B · Certified

**Hypotheses.** The CIR parameters are positive and the correlation is spatially Lipschitz and uniformly separated from ±1. The variance satisfies (H) and Theorem 2(ii). The initial law has nonnegative factor, finite first factor moment and finite exponential price moment.

**Conclusion.** There is a calibrated weak law with unweighted strip energy (1.4) and an adapted strong realization, with pathwise uniqueness for that law in each admissible Brownian convention.

**Formal proof.** Construct the flux approximation with an integer exponent above the regularity threshold and apply the flux criterion. This does not require the time score or a Feller condition.

**Scope.** Uniqueness is for a fixed calibrated law. No uniqueness of the nonlinear law is asserted.

Lean declaration `LSV.Calibration.CIR.strong_holder`
after `import LSV.Calibration.CIR.StrongHolder`. [Lean source](../LSV/Calibration/CIR/StrongHolder.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong calibration for every positive CIR index from a positive initial moment

`dfm.calibration.cir-positive-moment` · Level B · Certified

**Hypotheses.** Assumptions (H), (R) and (R′), integrable initial asset, nonnegative initial factor and finite moment of order b > max(3, 1 + 1/ν).

**Conclusion.** A calibrated weak solution satisfies the strip dissipation estimate (6). Its law has strong realizations under each applicable noise convention, with pathwise uniqueness and uniqueness in law at fixed conditional mean.

**Formal proof.** Use truncated masses and two nested dyadic limits. Transfer the time derivative with (68), sum the five powers and absorb the source with a small prefactor before removing the smoothing.

**Scope.** The inequality on b is strict. The conditional mean is fixed for the uniqueness conclusion. No inverse moment of the initial factor is required.

Lean declaration `LSV.Calibration.CIR.Extension.theorem_three`
after `import LSV.Calibration.CIR.MassExistence`. [Lean source](../LSV/Calibration/CIR/MassExistence.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong calibration for the selected V5 law with given scalar score

`dfm.calibration.strong-score` · Level B · Certified

**Hypotheses.** Inputs of weak_of_score, autonomous factor coefficients and factor pathwise uniqueness for the specified initial factor marginal.

**Conclusion.** One measurable solution map realizes the same calibrated law on all prescribed Brownian input spaces in the chosen universe.

**Formal proof.** Apply logarithmic comparison to two conditional copies after price-first rotation. Decode the diagonal conditional law and transfer the equations.

**Scope.** The comparison concerns copies of one selected law.

Lean declaration `LSV.Calibration.V5.strong_of_score`
after `import LSV.Calibration.V5.StrongSolution`. [Lean source](../LSV/Calibration/V5/StrongSolution.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Strong calibration of the three-halves model on a prescribed factor driver

`dfm.calibration.three-halves` · Level B · Certified

**Hypotheses.** The CIR loading assumptions with g₁ zero and g₂ positive, initial price integrable and factor moments of orders m and −p with 0 < p < ν−1 and m > (1+p)/p.

**Conclusion.** A strong solution of the calibrated three-halves equation on any prescribed independent factor-first Brownian pair. The factor D=g₂²/Y has positive diffusion amplitude with reflected driver and price correlation −ρ.

**Formal proof.** Prove the reciprocal Itô identity by stochastic sums on bounded stops and exhaust the horizon. Reflect the Brownian input and the actual Itô approximations of the integrand.

**Scope.** The solution map retains the CIR state Y. The transformed diffusion needs only pathwise finite energy.

Lean declaration `LSV.Calibration.V5.CIRLoading.Orders.reciprocal_existence`
after `import LSV.Calibration.V5.ThreeHalvesTheorem`. [Lean source](../LSV/Calibration/V5/ThreeHalvesTheorem.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Strong calibration under the dyadic flux criterion

`dfm.calibration.cir-strong-flux` · Level B · Certified

**Hypotheses.** Lipschitz correlation, integrable initial asset and nonnegative integrable initial factor, with the canonical price flux satisfying (6.3) for an integer power at least two.

**Conclusion.** A selected calibrated law satisfies (1.4) and admits fixed-law comparison and strong realization in every admissible convention.

**Formal proof.** Absorb the signed term with Lemma 4, obtain the full uniform unweighted bound (6.7), then use strong compactness, section energies and comparison.

**Scope.** The conversion from spatial Hölder control to (6.3) is a distinct step.

Lean declaration `LSV.Calibration.CIR.strong_flux`
after `import LSV.Calibration.CIR.StrongFlux`. [Lean source](../LSV/Calibration/CIR/StrongFlux.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong calibration with a smooth target and a variable correlation gap

`dfm.calibration.strong-smooth` · Level B · Certified

**Hypotheses.** V5 factor bounds, SecondDerivative for the scalar target, scale integrability, autonomy and factor pathwise uniqueness for the given initial marginal.

**Conclusion.** A weak solution with an exact conditional moment, regularity and a strong realization of that same law.

**Formal proof.** Construct the scored scalar coupling and select a single joint law satisfying Lemma 4, then transfer to the prescribed inputs.

**Scope.** A bounded second derivative is still required by the scalar construction.

Lean declaration `LSV.Calibration.V5.strong_smooth`
after `import LSV.Calibration.V5.StrongSolution`. [Lean source](../LSV/Calibration/V5/StrongSolution.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Strong compactness of the regularized CIR joint densities

`dfm.calibration.cir-regular-joint` · Level B · Certified

**Hypotheses.** A regularized family with uniformly bounded energy, finite initial factor second moment, m at least one and at least the CIR index, and its selected narrowly convergent subsequence.

**Conclusion.** The joint densities converge in space-time L¹ along that subsequence to a nonnegative measurable density giving the selected laws at almost every date.

**Formal proof.** Control translations by the conditional roots, small-ball bound and price score. Remove the tails and initial strip, then use convolution and convergence of masses.

**Scope.** The density representation is an almost-everywhere assertion in time.

Lean declaration `LSV.Calibration.CIR.Regularization.Family.Narrow.joint`
after `import LSV.Calibration.CIR.FamilyJoint`. [Lean source](../LSV/Calibration/CIR/FamilyJoint.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong compensated Gaussian coefficient derivatives in both CIR weights

`dfm.finance.cir-compensated-gaussian-polynomial-orbits` · Level B · Certified

**Hypotheses.** Tail parameter at least one, a polynomial of relative price jets, and the physical CIR band parameters.

**Conclusion.** The translated polynomial coefficient path has all finite-order strong Bochner derivatives in both physical weights, with a bound independent of price center and horizon.

**Formal proof.** The quotient rule supplies the derivation of the polynomial algebra. Bounded continuous derivative paths and their spatial Lipschitz bounds give the strong Bochner derivatives.

**Scope.** The result controls coefficient orbits at fixed reference parameters and polynomial.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCompensatedGaussian_polynomialPath_orbits`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPolynomialOrbits`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPolynomialOrbits.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Strong convergence of the CIR conditional means in L¹

`dfm.calibration.cir-young-strong-mean` · Level B · Certified

**Hypotheses.** A Young limit and an integrable initial factor.

**Conclusion.** The integral of the absolute error of the conditional mean tends to zero.

**Formal proof.** Pass to almost everywhere convergent subsequences for the error capped by a constant plus the limiting mean. Bound the remainder by (39).

**Scope.** The conclusion concerns the first conditional moment of the chosen subsequence.

Lean declaration `LSV.Calibration.CIR.FirstMoment.Young.strong_mean`
after `import LSV.Calibration.CIR.YoungStrong`. [Lean source](../LSV/Calibration/CIR/YoungStrong.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong convergence of the V5 joint densities

`dfm.calibration.compactness` · Level B · Certified

**Hypotheses.** A V5 approximation sequence on a countable core of smooth compactly supported tests.

**Conclusion.** One subsequence converges narrowly at every date to a continuous curve with the prescribed initial and price laws. Its densities converge strongly in space-time L¹.

**Formal proof.** Use confinement, the uniform time modulus for moments and a countable extraction. Control spatial smoothing errors through the score powers of the zero extensions.

**Scope.** Identification of the generator is a separate step.

Lean declaration `LSV.Calibration.V5.Sequence.compactness`
after `import LSV.Calibration.V5.StrongDensity`. [Lean source](../LSV/Calibration/V5/StrongDensity.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Strong price derivative of weakly differentiable CIR flux data

`dfm.finance.cir-bochner-flux-price-derivative` · Level B · Certified

**Hypotheses.** The positive CIR parameters give gamma shape above one. The normalized flux pair and its weak price derivative are both square-integrable in the selected time and factor weight.

**Conclusion.** The price translation of the normalized flux pair has the specified strong derivative in the Bochner norm at zero.

**Formal proof.** Compact interior tests identify the pointwise translation generator by the fundamental theorem of calculus. The translation norm controls the squared difference quotient on a neighborhood, so dominated convergence lifts the derivative to the Bochner space.

**Scope.** The statement uses the fixed stationary factor weights and a pointwise weak derivative identity for almost every time.

Lean declaration `DufetelleMath.MathematicalFinance.hasDerivAt_cirBochnerFluxPriceOrbit_of_weakDerivative`
after `import DufetelleMath.MathematicalFinance.CIRBochnerFluxPriceDerivative`. [Lean source](../DufetelleMath/MathematicalFinance/CIRBochnerFluxPriceDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Strong realization at the critical conditional mass exponent

`dfm.calibration.cir-strong-weighted` · Level B · Certified

**Hypotheses.** A calibrated limiting law with weighted strip energy and correlation Lipschitz in price. Each strip satisfies either (C) or conditional small-ball decay with exponent at least two thirds.

**Conclusion.** The joint law admits strong realization in both admissible conventions, with uniqueness among copies driven by the same input and having that law.

**Formal proof.** Sum truncated reciprocal moments on geometric shells. Bound increments of the squared compensated norm by a vanishing fraction of the weighted energy to include the endpoint exponent.

**Scope.** The conditional bound is on almost every time and price section. The uniqueness assertion fixes the joint law.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.WeakSolution.strong_weighted`
after `import LSV.Calibration.CIR.WeightedCriteria`. [Lean source](../LSV/Calibration/CIR/WeightedCriteria.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong realization from a sequence of compensated mass estimates

`dfm.calibration.cir-strong-compensated` · Level B · Certified

**Hypotheses.** A calibrated limiting law with weighted strip energy, correlation Lipschitz in price and condition (C) on each strip.

**Conclusion.** Copies with that law and common inputs coincide and there is a strong realization for each admissible convention.

**Formal proof.** The endpoint cost is bounded by the squared compensated mass error. The integrated horizontal cost times the radius squared tends to zero by dominated convergence.

**Scope.** Condition (C) concerns conditional distributions on a sequence of radii and is not inferred from the marginal CIR small-ball estimate.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.WeakSolution.strong_compensated`
after `import LSV.Calibration.CIR.MassCompensation`. [Lean source](../LSV/Calibration/CIR/MassCompensation.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Strong realization under the V5 assumptions

`dfm.calibration.strong-v5` · Level B · Certified

**Hypotheses.** Hypotheses for V5 weak existence, factor autonomy and pathwise factor uniqueness at the given marginal.

**Conclusion.** The same selected calibrated law has a strong realization on each prescribed input space.

**Formal proof.** Use the normalized log moment, pointwise rotation, conditional comparison and a common measurable decoder.

**Scope.** Uniqueness for solutions with other nonlinear laws is outside the conclusion.

Lean declaration `LSV.Calibration.V5.strong_existence`
after `import LSV.Calibration.V5.Theorem`. [Lean source](../LSV/Calibration/V5/Theorem.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Strong translation jets of uniform physical CIR flux data

`dfm.finance.cir-uniform-physical-flux-strong-price-orbits` · Level B · Certified

**Hypotheses.** Positive CIR rate, gamma shape above one, a finite weak flux jet, and locally finite stationary energy measures.

**Conclusion.** The physical flux translation in each price band is strongly differentiable to the prescribed order, with every derivative bounded by the uniform data norm at zero shift.

**Formal proof.** Closed weighted test conditions hold at common dates by separability. The spatial weak derivative then generates the strong horizontal translation at every finite order.

**Scope.** The estimate applies separately at each stationary factor weight.

Lean declaration `DufetelleMath.MathematicalFinance.cirUniformFluxPriceSpace_localOrbit`
after `import DufetelleMath.MathematicalFinance.CIRUniformFluxPhysicalOrbits`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformFluxPhysicalOrbits.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Subcritical joint density regularity with a variable correlation gap

`dfm.calibration.sobolev-v5` · Level B · Certified

**Hypotheses.** A sequence of corrected V5 moment solutions, a strong density limit satisfying the plane equation, positive lower time and an allowed exponent r.

**Conclusion.** The zero extension and its r-th root satisfy both space-time Sobolev estimates in (14).

**Formal proof.** Bound the root derivatives on each strip, use strong convergence of densities, and close the weak derivative identities.

**Scope.** The critical endpoint is excluded.

Lean declaration `LSV.Calibration.V5.Sequence.plane_sobolev`
after `import LSV.Calibration.V5.Sobolev`. [Lean source](../LSV/Calibration/V5/Sobolev.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Tangent of the original-gamma moving marginal at nonnegative tilt

`dfm.finance.cir-moving-marginal-time-tangent` · Level B · Certified

**Hypotheses.** A differentiable nonnegative tilt path and a differentiable energy path in the corresponding moving centered kernel.

**Conclusion.** The marginal of the tangent is the negative tilt speed times the derivative of the gamma observation applied to the state.

**Formal proof.** A gamma square-norm Taylor estimate gives operator differentiation, followed by the chain rule for the centered observation.

**Scope.** The energy path and its zero moving observation are inputs.

Lean declaration `DufetelleMath.MathematicalFinance.cirMovingMarginal_tangent_at`
after `import DufetelleMath.MathematicalFinance.CIRMovingMarginalDerivativeAt`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMovingMarginalDerivativeAt.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Telescoping of the singular temporal pairing

`dfm.calibration.cir-dynamic-telescope` · Level B · Certified

**Hypotheses.** A fixed selected quadratic law satisfying (M) with exponent at least one.

**Conclusion.** The partial sums of the signed contributions from adjacent scales tend to the pairing of the temporal score with log(1/L).

**Formal proof.** Control the logarithmic ratios by a square-integrable majorant, identify the pointwise limit, then telescope the finite sums.

**Scope.** Convergence is for each fixed law. Uniform estimates on the sum require the localized evolution.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.telescope`
after `import LSV.Calibration.CIR.DynamicTelescope`. [Lean source](../LSV/Calibration/CIR/DynamicTelescope.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Temporal price score from a bounded weak second spatial derivative

`dfm.calibration.cir-spatial-score` · Level B · Certified

**Hypotheses.** Uniformly elliptic Lipschitz target, scalar price equation and an essentially bounded weak second derivative in space.

**Conclusion.** The time derivative of the price curve is represented by a Borel score square integrable against the time-squared weighted occupation law.

**Formal proof.** Estimate a spatially mollified Fisher information, control the commutator by the Lipschitz representative of the first derivative and identify the weak limit by strong convergence of the density roots.

**Scope.** This is a sufficient condition for the temporal score estimate.

Lean declaration `LSV.Calibration.CIR.Fisher.spatial_score`
after `import LSV.Calibration.CIR.ReferenceSpatial`. [Lean source](../LSV/Calibration/CIR/ReferenceSpatial.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### The Gaussian trace of a deterministic early market

`dfm.finance.gaussian-point-start-trace` · Level B · Certified

**Hypotheses.** The deterministic price and factor loadings are bounded and measurable. The correlation is bounded by one, and the unit-clock driver is continuous and Gaussian with the prescribed martingale identities.

**Conclusion.** The effective correlated price–factor trace on the product driver is jointly Gaussian. Its covariance blocks are the integrals of the squared loadings and their product times the correlation.

**Formal proof.** Use deterministic Gaussian Ito integrals for all three loadings, share the correlated driver, and place the remaining factor noise on an independent copy. Apply the Ito covariance identity and sum the factor variances.

**Scope.** The result describes the early deterministic segment. Propagation after the early trace uses the later model's graph and coefficients.

Lean declaration `DufetelleMath.MathematicalFinance.exists_pointStartItoGaussianTrace`
after `import DufetelleMath.MathematicalFinance.PointStartGaussianTrace`. [Lean source](../DufetelleMath/MathematicalFinance/PointStartGaussianTrace.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### The heavy order-zero flux determines the full physical source jet

`dfm.finance.cir-flux-jet-uniqueness` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate, locally finite energy measures and two members of the paired flux space at order n with equal heavy order-zero data at all localization centers.

**Conclusion.** The two sources agree in every coordinate, including the additional light derivative of order n + 1.

**Formal proof.** Each weak derivative is the norm derivative of the translated Bochner flux. Uniqueness of this derivative propagates equality along the finite jet. Restriction from heavy to light gives the order-zero equality at the other weight.

**Scope.** Equality is required for the order-zero flux pairs themselves. Equality of their divergences is a different condition.

Lean declaration `DufetelleMath.MathematicalFinance.cirPairedFluxJet_ext_heavy_zero`
after `import DufetelleMath.MathematicalFinance.CIRWeakFluxJetExt`. [Lean source](../DufetelleMath/MathematicalFinance/CIRWeakFluxJetExt.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### The localized conditional flux estimate (10.12)

`dfm.calibration.cir-dynamic-flow` · Level B · Certified

**Hypotheses.** Quadratic construction with a strictly positive CIR index, and a bin in a dyadic boundary layer.

**Conclusion.** The normalized flux increment satisfies the localized bound with one power of the bin level, a boundary weight and a square-integrable energy scale.

**Formal proof.** Center the biased multiplier, control its derivative by the localized root norm, then compare the two logarithmic coefficients at adjacent radii.

**Scope.** This estimates the expression for the current. The weak mass evolution is a separate identity.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.estimate_twelve`
after `import LSV.Calibration.CIR.DynamicFlowJump`. [Lean source](../LSV/Calibration/CIR/DynamicFlowJump.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### The narrow limit has the original price marginals at every date

`dfm.calibration.cir-regular-projection` · Level B · Certified

**Hypotheses.** A family of quadratic regularizations with the displayed uniform approximation and coefficient bounds. Finite initial second factor moment for the extraction theorem.

**Conclusion.** Extract one subsequence of joint laws converging at every date. Every such limit has the prescribed price law at all dates including zero.

**Formal proof.** Control tails by a scalar cutoff and the CIR second moment. Apply Arzelà–Ascoli on a compact set of probability measures using the uniform modulus for smooth tests. Pass to the scalar equation by uniform coefficient approximation and use uniqueness.

**Scope.** Convergence of the projected laws alone does not identify the conditional variance in the joint equation.

Lean declaration `LSV.Calibration.CIR.Regularization.Family.Narrow.projected`
after `import LSV.Calibration.CIR.FamilyCalibration`. [Lean source](../LSV/Calibration/CIR/FamilyCalibration.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### The projected price balance (40) before and after the Young limit

`dfm.calibration.cir-price-projection-first-moment` · Level B · Certified

**Hypotheses.** A calibrated Young limit as in (38) with integrable initial factor, a Borel correlation, compact smooth price and factor tests and any maturity in the horizon.

**Conclusion.** The increment of the joint test is the integral over the common price base of the four averaged conditional coordinates in (40). The truncated and centered equations also hold at every maturity.

**Formal proof.** Disintegrate the tensor balance with respect to the price. Express the mixed coefficient using a bounded multiplier of the ordinary and biased coordinates. Take weak limits on every Borel part of the price occupation measure.

**Scope.** The resulting balance holds for a mixture. It is not by itself a proof of (41) or of a calibrated nonlinear weak solution.

Lean declaration `LSV.Calibration.CIR.FirstMoment.Young.equation_forty`
after `import LSV.Calibration.CIR.ProjectionLimit`. [Lean source](../LSV/Calibration/CIR/ProjectionLimit.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### The source integral in the layer summation (10.13)

`dfm.calibration.cir-dynamic-source` · Level B · Certified

**Hypotheses.** The common weighted integral of one plus the two energies and the regular quotient is at most K times the energy.

**Conclusion.** The normalized source has weighted absolute integral bounded by a constant times the logarithmic scale, the square root of the bin level divided by the radius under the root, and the total energy.

**Formal proof.** Integrate the factor generator by parts in the relative vertical profile, then cancel the projected mass in the product of the flux and the log gradient.

**Scope.** The identity between these expressions and the distributional time derivative is separate.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.estimate_thirteen`
after `import LSV.Calibration.CIR.DynamicSource`. [Lean source](../LSV/Calibration/CIR/DynamicSource.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### The uniform energy bound of Theorem 4 for classical price regularizations

`dfm.calibration.cir-dynamic-energy` · Level B · Certified

**Hypotheses.** Inverse moment exponent above two, sufficiently large time power, spatially Lipschitz correlation, finite initial exponential price and second factor moments, shared ellipticity and price Lipschitz bounds. For the energy conclusion assume (M), the signed inequality (10.1) and a classical price density for the regularized coefficient.

**Conclusion.** Construct quadratic solutions satisfying (10.1) with common constants for targets with bounded weak second derivative. Bound N simultaneously for every such construction meeting the classical and inverse moment conditions.

**Formal proof.** Use the weak layer balances, bound cutoff errors by the variation of the time weight, apply the uniform logarithmic approximation, sum in both indices and absorb the signed term.

**Scope.** The classical scalar regularity is explicit. The statement concerns the energy of the regularizations and leaves the passage to the nonsmooth limit separate.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.conditional_energy`
after `import LSV.Calibration.CIR.DynamicEnergy`. [Lean source](../LSV/Calibration/CIR/DynamicEnergy.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Three-halves calibration in the original model parameters

`dfm.calibration.three-halves-inputs` · Level B · Certified

**Hypotheses.** Spatially Lipschitz target satisfying (H), positive initial variance, integrable initial price, positive a and σ, b > −σ²/2 and absolute return correlation below one.

**Conclusion.** Both Brownian conventions realize one calibrated law for the full three-halves range. The price-first driver of the variance is the prescribed correlated combination.

**Formal proof.** Combine the two actual CIR integrals by their bracket identities and uniqueness, reflect the orthogonal input and use the reciprocal Itô theorem.

**Scope.** The deterministic-start result allows random initial prices. Orders.from_reciprocal gives the random-start statement with the two moment requirements.

Lean declaration `LSV.Calibration.V5.CIRLoading.Inputs3.deterministic`
after `import LSV.Calibration.V5.ThreeHalvesTable`. [Lean source](../LSV/Calibration/V5/ThreeHalvesTable.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Three-halves occupation density and local Sobolev regularity

`dfm.calibration.three-halves-density` · Level B · Certified

**Hypotheses.** A calibrated CIR loading solution with g₁ zero and g₂ positive. Positive time slab and an allowed exponent r.

**Conclusion.** The joint occupation density at variance v is g₂²/v² times the original density at g₂²/v. On any compact positive variance interval, the root and density admit extensions with the spatial and mixed time norms of (14).

**Formal proof.** Use the one-dimensional Jacobian, test pullback and product rule on a smooth cutoff supported away from zero. Bound both derivatives after substitution.

**Scope.** The extension may depend on the variance interval. No global derivative estimate for the reciprocal coordinate is asserted.

Lean declaration `LSV.Calibration.V5.CIRLoading.canonical3`
after `import LSV.Calibration.V5.ThreeHalvesDensity`. [Lean source](../LSV/Calibration/V5/ThreeHalvesDensity.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Threshold reset put on the compensated Gaussian CIR branch

`dfm.finance.cir-compensated-calibrated-reset` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one, positive variance below the order-independent frozen cap and finite jet index n ≥ 2.

**Conclusion.** On the original calibrated branch the threshold reset put has an analytic path expectation at each interior market point for all ordered dates and all real thresholds. Its derivative pairs the change of each propagation with the frozen other argument. The half-ball remainder is bounded by 2P times the squared market norm divided by the squared radius.

**Formal proof.** The terminal digital cuts the light pivot to a set of mass at most exp(u). Integrate its bounded bilinear pairing with the contractive reset mark. Identify the pairing with the physical expectation and differentiate the two analytic propagations.

**Scope.** The price radius and bound are existential and may depend on the market, schedule and threshold. The initial density is the calibrated reference.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_calibratedReset`
after `import DufetelleMath.MathematicalFinance.CIRResetBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRResetBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Threshold reset put on the stationary CIR branch

`dfm.finance.cir-stationary-calibrated-reset` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one, positive variance below the stationary cap, order s ≥ 4, pointwise time continuity of correlation, strict uniform bound below one in absolute value and bounded price derivatives through order s+3.

**Conclusion.** On the original calibrated branch the threshold reset put has an analytic path expectation at each interior market point for all ordered dates and all real thresholds. Its derivative pairs the change of each propagation with the frozen other argument. The half-ball remainder is bounded by 2P times the squared market norm divided by the squared radius.

**Formal proof.** The terminal digital cuts the light pivot to a set of mass at most exp(u). Integrate its bounded bilinear pairing with the contractive reset mark. Identify the pairing with the physical expectation and differentiate the two analytic propagations.

**Scope.** The duration can depend on the order. The price radius and bound are existential and may depend on the market, schedule and threshold. The initial density is the calibrated reference.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_calibratedReset`
after `import DufetelleMath.MathematicalFinance.CIRResetBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRResetBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Time evolution of the finite-rank CIR calibration energy

`dfm.calibration.cir-energy-identity` · Level B · Certified

**Hypotheses.** A solution of the corrected moments equation with a scalar price coupling satisfying the price equation. The potential is twice differentiable on the open ray and its CIR drift has an integrable power bound.

**Conclusion.** On every closed positive time strip the optimal value is absolutely continuous. Its derivative is the temperature rate times entropy, plus temperature times the expected joint generator of the entropy test, plus expected potential drift.

**Formal proof.** Extend the price equation to compact C² tests by convolution. Compare the optimizing values at both endpoints of each time cell. Cancel the conditional size bias and separate the generator terms using the explicit derivatives of the partition.

**Scope.** This is the identity at finite rank. Uniform estimates require control of its signed terms.

Lean declaration `LSV.Calibration.CIR.Scheme.energy_identity`
after `import LSV.Calibration.CIR.EnergyIdentity`. [Lean source](../LSV/Calibration/CIR/EnergyIdentity.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Time zero extension of CIR flux tests and weight restrictions

`dfm.finance.cir-flux-initial-interval-test-extension` · Level B · Certified

**Hypotheses.** Matching short-interval and extended flux coordinates in each band.

**Conclusion.** The weak value and price derivative tests extend by zero, and restriction from the heavy to the light factor weight commutes with the time extension.

**Formal proof.** Each flux test and weight restriction is the time lifting of a bounded spatial map, which commutes with zero extension.

**Scope.** The weak observations are stated on normalized flux families in the stationary weighted pivots.

Lean declaration `DufetelleMath.MathematicalFinance.cirUniformFluxValueTest_initialIntervalExtension`
after `import DufetelleMath.MathematicalFinance.CIRFluxInitialIntervalTestExtension`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFluxInitialIntervalTestExtension.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Top-order scalar derivatives against CIR energy fibres on a price band

`dfm.finance.cir-uniform-scalar-jet-fibre-products` · Level B · Certified

**Hypotheses.** CIR shape ν > 1, positive rate, positive finite horizon, integer center and scalar order s. At the heavy weight the state is in the square-time energy space. At the light weight a heavy trace and its first price translation derivative are given.

**Conclusion.** Every scalar coordinate through order s acts on the heavy energy fibre. Through order s + 1 the scalar square-time jet acts on the light fibre represented by a continuous heavy trace. Both band products obey explicit bounds in the same uniform scalar norm with constants independent of the center and horizon.

**Formal proof.** Restrict the weighted scalar pivot to a unit band. Use the Hardy bound in the heavy energy graph and the continuous price trace from a heavy translation derivative at the light level. Apply the two mixed Bochner product inequalities and the uniform jet coordinate bounds.

**Scope.** These are bounds for individual terms of the Leibniz expansion. Identification of their sums as compatible weak flux jets is separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirScalarJetFibreProducts`
after `import DufetelleMath.MathematicalFinance.CIRScalarJetFibreProducts`. [Lean source](../DufetelleMath/MathematicalFinance/CIRScalarJetFibreProducts.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Transfer from fixed-law uniqueness to a strong CIR calibration map

`dfm.calibration.cir-realization` · Level B · Certified

**Hypotheses.** A calibrated weak solution from the construction and uniqueness of coupled copies of its fixed path law in the chosen convention.

**Conclusion.** One Borel map of the initial pair and both Brownian paths realizes the same law on every prescribed basis after relative completion.

**Formal proof.** Rotate, transfer the three two-driver equations, duplicate conditionally on the input and decode the diagonal conditional law.

**Scope.** Uniqueness for the price coordinate is a hypothesis at this step.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.WeakSolution.realization`
after `import LSV.Calibration.CIR.Realization`. [Lean source](../LSV/Calibration/CIR/Realization.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Triangular inversion on the full light CIR time graph

`dfm.finance.cir-light-full-triangular-inverse` · Level B · Certified

**Hypotheses.** The physical zero-trace operator intertwines the scalar projection and the centered section with two invertible diagonal operators.

**Conclusion.** The complete light operator is invertible on the actual closed time graph and the full dual Bochner space.

**Formal proof.** The physical complementary graph decomposition identifies the projected and lifted equations with the two coordinate equations. Triangular inversion solves the scalar coordinate first and compensates its contribution to the centered load.

**Scope.** The diagonal inverses are supplied as hypotheses. Their quantitative bounds and the coupling factor are tracked by the general triangular estimate.

Lean declaration `DufetelleMath.MathematicalFinance.isInvertible_cirLightFullEvolution_of_diagonals`
after `import DufetelleMath.MathematicalFinance.CIRLightEvolutionFromDiagonals`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLightEvolutionFromDiagonals.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Two weak derivative criteria for the temporal price score

`dfm.calibration.cir-lemma-three` · Level B · Certified

**Hypotheses.** Scalar price equation with a uniformly elliptic Lipschitz target and either an essentially bounded distributional time derivative or a bounded weak second spatial derivative.

**Conclusion.** The temporal price score satisfies (T), including the square estimate with weight t².

**Formal proof.** Construct a common Lipschitz representative from the weak time sections. Test the continuity equation against moving Lipschitz probes, estimate the variance commutator and take a weak limit.

**Scope.** No regularity in time is needed in the second spatial derivative case.

Lean declaration `LSV.Calibration.CIR.Fisher.lemma_three`
after `import LSV.Calibration.CIR.TemporalTransport`. [Lean source](../LSV/Calibration/CIR/TemporalTransport.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Unbounded price term at fixed target despite uniform unweighted energy

`dfm.calibration.cir-price-term` · Level B · Certified

**Hypotheses.** The CIR index ν lies strictly between zero and one.

**Conclusion.** One uniformly elliptic Lipschitz target and one sequence of joint densities with its price marginal have uniformly bounded conditional moments, entropy and unweighted root energy. The price term tends to positive infinity for each nonnegative real time exponent.

**Formal proof.** Center an exponential layer under the size-biased gamma law. Its true mean has an explicit logarithm. Pair its gradient with the spatial flux of a Gaussian perturbation and use a positive lower bound for the average squared cosine.

**Scope.** The densities are auxiliary sections. The construction imposes no joint evolution and gives no conclusion against existence of solutions.

Lean declaration `LSV.Calibration.CIR.Wave.proposition_three`
after `import LSV.Calibration.CIR.LayerObstruction`. [Lean source](../LSV/Calibration/CIR/LayerObstruction.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform CIR flux bounds for all smoothing scales and real powers

`dfm.calibration.cir-flux-all-scales` · Level B · Certified

**Hypotheses.** Common ellipticity and regularity bounds and a spatial derivative uniformly Hölder of exponent 0 < s < 1. Real exponents satisfy m ≥ P > 2.

**Conclusion.** For every 0 < d ≤ 1 one price flux and its spatial derivative satisfy both bounds of (17) with one constant for the entire family.

**Formal proof.** Choose a dyadic radius in [d,2d]. Compare each normalized error with the corresponding higher moment after multiplication by time. Integrate with the price law.

**Scope.** The derivative is a spatial section derivative at almost every time. The bound is integrated against the time-weighted price law.

Lean declaration `LSV.Calibration.CIR.Morrey.lemma_three_all`
after `import LSV.Calibration.CIR.FluxAllScales`. [Lean source](../LSV/Calibration/CIR/FluxAllScales.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform absorption of the regular temporal pairing

`dfm.calibration.cir-dynamic-separation` · Level B · Certified

**Hypotheses.** Quadratic constructions under the same conditions as (10.2), including (M).

**Conclusion.** For every positive epsilon, the absolute value of the signed pairing of the temporal score with log(M/L) is bounded by epsilon times the total energy plus a common constant.

**Formal proof.** Project the horizontal derivative of the size-biased root, integrate the regularized logarithm by parts in price and remove the regularization by dominated convergence.

**Scope.** The remaining signed pairing with log(1/L) requires separate control.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.uniform_regular`
after `import LSV.Calibration.CIR.DynamicSeparation`. [Lean source](../LSV/Calibration/CIR/DynamicSeparation.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform analytic price and covariance currents for physical perturbation jets

`dfm.finance.cir-physical-joint-action` · Level B · Certified

**Hypotheses.** Bounded measurable reference score, covariance and corrected price derivative on the light graph. Analytic scalar jet profiles of order at least two and analytic joint directions vanishing at the initial parameter. The price test score has a fixed essential bound.

**Conclusion.** Every sufficiently close market admits an analytic local action with the four exact Leibniz coefficients, including the price derivative of the joint multiplier. A single bound can be made arbitrarily small before choosing the length, measurable clock and test score. The scalar increments need not vanish at the reference.

**Formal proof.** Keep pointwise representatives in the complete algebra of bounded measurable fields. Read the value and first price derivative by bounded linear maps and multiply analytically. Identify each selected spatial class on the whole factor line and apply the bounded current action.

**Scope.** This constructs each joint contribution separately. Combining all contributions with the reference action and establishing the path law and pricing identities require further steps.

Lean declaration `DufetelleMath.MathematicalFinance.eventually_cirPhysicalJointAction`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalJointAction`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalJointAction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform bound for the full light stationary CIR inverse

`dfm.finance.cir-full-light-inverse-price-path-budget` · Level B · Certified

**Hypotheses.** Fixed stationary gamma shape above one, positive rate, actual continuous physical price coefficient paths and bounded inverses of their scalar and centered diagonal time-graph evolutions. The local and the linearized spatial forms have common norm envelopes.

**Conclusion.** The complete stationary light evolution has an inverse with an explicit norm bound in those envelopes and the gamma shape, uniform where the envelopes are common.

**Formal proof.** Use the exact scalar restriction and centered inclusion in the time and dual graphs. Bound their splitting and reconstruction norms and apply the triangular inverse budget to the physical blocks.

**Scope.** The estimate is for the light stationary energy weight.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirFullLightEvolutionEquiv_with_pricePathBudget`
after `import DufetelleMath.MathematicalFinance.CIRLightEvolutionPricePathBudgets`. [Lean source](../DufetelleMath/MathematicalFinance/CIRLightEvolutionPricePathBudgets.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform centered CIR inverse on initial intervals

`dfm.finance.cir-uniform-centered-physical-inverse` · Level B · Certified

**Hypotheses.** The continuous physical coefficients and normalized horizontal current map share common bounds. The spatial form satisfies a Gårding estimate on the centered graph. The evolution interval lies within the specified horizon.

**Conclusion.** The unshifted centered evolution is invertible. The graph norm of its inverse is bounded by the common coefficient and Gårding budgets and the upper time horizon.

**Formal proof.** The norm of the continuous physical form is controlled by its uniform coefficient envelope. The corresponding centered class has the continuous Gårding inverse, whose bound is monotone in the form norm and horizon.

**Scope.** The result uses the stationary CIR pivot and assumes the physical Gårding inequality for the chosen coefficient family.

Lean declaration `DufetelleMath.MathematicalFinance.cirCenteredPhysicalClassInverse_uniform_bound`
after `import DufetelleMath.MathematicalFinance.CIRUniformPhysicalClassInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformPhysicalClassInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform energy from localized estimates and transfer of the time derivative

`dfm.calibration.cir-dynamic-sum` · Level B · Certified

**Hypotheses.** A signed initial energy inequality, a regular quotient budget, a telescoping pairing, the localized density, flux and source estimates, and the weak transfer identity with a split logarithm.

**Conclusion.** The energies are uniformly bounded. The exponent choice works for p > 2 with flux factor B and for p > 1 with flux factor √B.

**Formal proof.** Normalize the four integrated costs and prove a localized product estimate. Choose a resolution with a small additional power of the inverse bin size, sum two geometric sequences and absorb the sublinear power and the small multiple of the energy.

**Scope.** This establishes the summation step in §10.4. The estimates and the weak transfer identity are inputs here. It does not derive them for the approximating laws from (M).

Lean declaration `LSV.Calibration.CIR.Dynamic.Tuning.uniform_of_estimates`
after `import LSV.Calibration.CIR.DynamicReduction`. [Lean source](../LSV/Calibration/CIR/DynamicReduction.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform energy under (M) from the weak price equation

`dfm.calibration.cir-weak-price-energy` · Level B · Certified

**Hypotheses.** Fix an inverse moment exponent above two, then a sufficiently large time power. Assume the market bounds, spatial Lipschitz continuity of correlation, finite initial exponential price and second factor moments, and common elliptic and price Lipschitz constants. Impose (M) on the constructions satisfying (10.1).

**Conclusion.** Construct solutions satisfying (10.1) for targets with bounded weak second derivative. For each common constant in (M), bound the energies simultaneously without any classical regularity premise on the price density.

**Formal proof.** Convolve the density, its weak derivatives and half flux on interior strips. A tangent inequality preserves the high moments and shifting the time weight costs at most 2^m. Transfer Lemma 7 back on compact boxes using uniform price convergence and L1 convergence of the time derivatives. Absorb the signed term after the two sums.

**Scope.** The inverse moment condition is conditional. This estimate concerns the regularized laws before extraction.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.energy_under_M`
after `import LSV.Calibration.CIR.InteriorEnergy`. [Lean source](../LSV/Calibration/CIR/InteriorEnergy.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform higher price derivatives of the two physical CIR solutions

`dfm.finance.cir-physical-paired-price-jets` · Level B · Certified

**Hypotheses.** Compensated Gaussian coefficients, compatible orders of source regularity, the light and ranked heavy equations, invertible diagonals with common graph estimates.

**Conclusion.** One bound controls the strong translated state derivatives up to n+1 at the light weight and n at the heavy weight uniformly over all indexed sources, centers and durations.

**Formal proof.** The light coefficient envelope transfers the full diagonal estimate to all translated derivatives. The projected light load then controls the heavy derivatives. The maximum of the two bounds suffices.

**Scope.** This estimate for solutions of the two equations precedes assembly in the weak physical jet spaces.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCompensatedGaussianPairedPriceJets`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPairedPriceJets`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPairedPriceJets.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform horizontal translations of the centered CIR energy graph

`dfm.finance.cir-centered-graph-price-translation` · Level B · Certified

**Hypotheses.** The stationary gamma shape exceeds one and the rate is positive. The input jet belongs to the closed energy graph with zero original gamma marginal.

**Conclusion.** Translation in price preserves the centered graph and costs at most exp(|h|/2) in its norm at each of the two factor weights.

**Formal proof.** Dominate the translated measure, transport all three jet coordinates by closure from smooth tests, and commute the translation with the original gamma fiber integral.

**Scope.** The result concerns spatial translations for the stationary factor weights.

Lean declaration `DufetelleMath.MathematicalFinance.cirCenteredGraph_priceShift_norm_le`
after `import DufetelleMath.MathematicalFinance.CIRPriceShiftMoments`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPriceShiftMoments.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform integrability of the approximating factor marginals

`dfm.calibration.cir-first-tail` · Level B · Certified

**Hypotheses.** A sequence of corrected moment solutions with a superlinear potential and the uniform budget of either regime.

**Conclusion.** Above a sufficiently high threshold the first moment tail is arbitrarily small at every date and rank, as in (7.1).

**Formal proof.** Use the ratio U(y)/y at infinity and compare the potential expectation to the larger of the initial and finite-rank bounds.

**Scope.** A uniform bound on the first moment alone would be insufficient.

Lean declaration `LSV.Calibration.CIR.Sequence.first_tail`
after `import LSV.Calibration.CIR.Tail`. [Lean source](../LSV/Calibration/CIR/Tail.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform light CIR solution jets from physical price and source envelopes

`dfm.finance.cir-light-physical-price-envelope-jets` · Level B · Certified

**Hypotheses.** Fixed stationary gamma parameters and common derivative envelopes for the physical price coefficients, the localization score, the normalized flux and the light inverse at zero shift.

**Conclusion.** All prescribed finite price derivatives of the complete light solution have a common bound in the normalized source norm.

**Formal proof.** Estimate the local and centered form derivatives separately. Combine them using the original gamma projection budget, and transfer the flux derivative through the time dual form. Apply the full light derivative estimate to the resulting budgets.

**Scope.** The estimate applies at the finite derivative order in the statement on the stationary light pivot.

Lean declaration `DufetelleMath.MathematicalFinance.exists_uniform_cirFullLightRawPriceJet_bounds`
after `import DufetelleMath.MathematicalFinance.CIRUniformFullLightRawPriceJet`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformFullLightRawPriceJet.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform localized estimates for the constructed fields

`dfm.calibration.cir-dynamic-estimates` · Level B · Certified

**Hypotheses.** Common ellipticity and price Lipschitz bounds, finite second moment of the initial factor, tuning with inverse exponent greater than two and a sufficiently large time power. The selected laws satisfy (M).

**Conclusion.** One constant gives all six bounds needed in the layer estimates, for every target regularization and both dyadic indices.

**Formal proof.** Combine the common energy budget, ordinary and biased small ball probabilities, the inverse moment budget and (10.11) through (10.13).

**Scope.** The transfer identity against smooth errors and compactness in the target index are distinct steps.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.uniform_estimates`
after `import LSV.Calibration.CIR.DynamicEstimates`. [Lean source](../LSV/Calibration/CIR/DynamicEstimates.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform logarithmic approximation over smooth price targets

`dfm.calibration.cir-log-family` · Level B · Certified

**Hypotheses.** Classical positive price densities solving the scalar equation for smooth targets with the same ellipticity and price Lipschitz bounds, on a fixed time horizon. P > 2 and ε ≥ 0.

**Conclusion.** For some integer N at least 4P, every time weight exponent m ≥ N/2 gives a common approximation bound at all resolutions. The bound is independent of the chosen smooth coefficient and the initial law.

**Formal proof.** Use uniform Gaussian transition and interior estimates to make the V5 dyadic score constant uniform. Sum the weighted masses and moments and apply the spatial log approximation.

**Scope.** The classical scalar equation is required on the open positive-time strip. This does not establish smoothness for a general Borel coefficient.

Lean declaration `LSV.Calibration.CIR.LogApprox.uniform`
after `import LSV.Calibration.CIR.LogFamily`. [Lean source](../LSV/Calibration/CIR/LogFamily.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform logarithmic decomposition for time powers m ≥ P + 1

`dfm.calibration.cir-log-sparse` · Level B · Certified

**Hypotheses.** Classical positive price densities solving the scalar equation under common ellipticity and price Lipschitz bounds, with P > 2, ε ≥ 0 and m ≥ P + 1.

**Conclusion.** At every resolution ℓ in (0,1] the smooth decomposition has uniform residual at most 2ℓ. Both the spatial derivative of the residual and the scaled time derivative of the approximation have bounded Pth moments under the weighted price law.

**Formal proof.** Select every kth mollification, retaining the original correction thresholds. At active scales the derivative bound involves the envelope to power 2 + 2/k. Choose k as the ceiling of 2P + 1.

**Scope.** Classical representatives are used for the regularized targets. The conclusion concerns positive times.

Lean declaration `LSV.Calibration.CIR.LogApprox.sparse_uniform`
after `import LSV.Calibration.CIR.LogLemmaFive`. [Lean source](../LSV/Calibration/CIR/LogLemmaFive.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform marginal CIR inverse on the physical price path

`dfm.finance.cir-physical-scalar-uniform-price-path-inverse` · Level B · Certified

**Hypotheses.** Fixed stationary gamma parameters, a compact time interval bounded by a fixed duration, and continuous physical price coefficient paths with positive principal lower bound and common essential supremum envelopes.

**Conclusion.** The complete scalar marginal block has a bounded inverse with an explicit norm budget determined by the common coefficient and duration bounds.

**Formal proof.** Collect the principal and two first-order terms and the reaction in the scalar weighted form. Their common envelopes give a uniform Gårding estimate for the actual Bochner coefficient class, yielding the parabolic inverse and norm bound.

**Scope.** The physical coefficient envelopes are hypotheses of the estimate.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCollectedScalarEvolutionEquiv_uniform_bound`
after `import DufetelleMath.MathematicalFinance.CIRCollectedScalarUniformInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCollectedScalarUniformInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform marked gamma moment for a joint price and factor multiplier

`dfm.finance.cir-uniform-joint-marked-factor-jet` · Level B · Certified

**Hypotheses.** Shape ν above one, positive rate and horizon, either factor weight, bounded joint mark jet with measurable slices, pointwise time continuity and smooth price derivatives on the positive half-plane. The physical state jet has bounded coordinates, the weak price identities and compatible order-zero pivots.

**Conclusion.** One scalar price jet represents the marked moment at each center and date. It has s continuous time coordinates in addition to the value and one higher price derivative in square time. The norm bound is max(2^s A, (s+2) 2^(s+1) A), where A is the product of sqrt(1+1/ν), the mark bound and the state bound.

**Formal proof.** Test on the smooth interior core, extend by continuity and identify lower horizontal terms by weak derivatives. Assemble the Leibniz coordinates and use the square root profile on the last energy jet. Transport the order-zero pivot under a change of center.

**Scope.** A moment estimate for the specified physical state. The proof does not construct the full perturbed diffusion.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirUniformMarkedFactorJet`
after `import DufetelleMath.MathematicalFinance.CIRUniformMarkedFactorJet`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformMarkedFactorJet.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform paired order-zero inverse at the compensated physical CIR reference

`dfm.finance.cir-compensated-gaussian-uniform-paired-budget` · Level B · Certified

**Hypotheses.** Positive CIR rate and volatility parameter, gamma shape above one, tail parameter at least one, and strictly positive variance below a common cap.

**Conclusion.** For every price center and subinterval of a fixed maximum horizon, the complete light and local heavy solves agree after restriction, with one common norm bound on the paired map.

**Formal proof.** The compensated physical coefficient and Gårding estimates are independent of center and horizon. The two diagonal inverse budgets feed the matched physical solve, and the light local injectivity proves compatibility.

**Scope.** The statement concerns order-zero paired resolution along the compensated Gaussian reference.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCompensatedGaussianUniformPairedBudget`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianUniformPairedBudget`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianUniformPairedBudget.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform physical coefficient orbits at the stationary CIR price reference

`dfm.finance.cir-stationary-initial-price-physical-orbits` · Level B · Certified

**Hypotheses.** Gamma shape above one, positive rate, nonnegative variance, strong continuous time dependence of the bounded correlation and a common bound on its spatial derivatives through order n+2.

**Conclusion.** All six coefficient orbits have strong derivatives through order n at both stationary energy weights, with one bound over price centers and horizons.

**Formal proof.** Uniform difference quotients give continuous time paths of the spatial derivatives. The covariance is a constant multiple of the correlation, and the stationary drift and signed score have explicit bounds.

**Scope.** The estimate applies to the physical coefficient paths used in the stationary reference.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirStationaryInitialPriceOrbitEnvelope`
after `import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceOrbitEnvelope`. [Lean source](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPriceOrbitEnvelope.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform positive leverage quotient of scalar calibration jets

`dfm.lsv.uniform-relative-leverage-quotient` · Level B · Certified

**Hypotheses.** The shared uniform evaluation budget of the market, marginal and factor moment scalar jets is at most one quarter.

**Conclusion.** At every date and log-price the relative quotient is between nine twentieths and twenty-five twelfths. Its deviation from one and the deviation of its square root are each bounded by five times the common budget.

**Formal proof.** The representative estimates convert each uniform jet norm to the same pointwise radius, to which the quantitative quotient and square-root inequalities apply.

**Scope.** The common uniform jet budget is a hypothesis.

Lean declaration `DufetelleMath.MathematicalFinance.cirRelativeScalarPriceTimeMultiplier_bounds`
after `import DufetelleMath.MathematicalFinance.CIRRelativeScalarPriceTimeMultiplierBounds`. [Lean source](../DufetelleMath/MathematicalFinance/CIRRelativeScalarPriceTimeMultiplierBounds.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform positive margin of the relative calibration denominator

`dfm.lsv.uniform-relative-denominator-margin` · Level B · Certified

**Hypotheses.** A scalar price jet of order at least two with uniform norm times the evaluation constant at most one half.

**Conclusion.** The representative added to one lies between one half and three halves at every date and log-price.

**Formal proof.** Apply the uniform linear evaluation bound to the zeroth jet component and use the pointwise absolute-value bound.

**Scope.** The jet norm is supplied as a hypothesis.

Lean declaration `DufetelleMath.MathematicalFinance.scalarPriceRepresentative_add_one_bounds`
after `import DufetelleMath.MathematicalFinance.CIRUniformScalarRepresentativeDenominatorBounds`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformScalarRepresentativeDenominatorBounds.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform price derivatives of the complete light CIR solution

`dfm.finance.cir-full-light-price-jet-uniform-bound` · Level B · Certified

**Hypotheses.** Actual full light physical coefficient and normalized flux paths with finitely many price derivatives, common coefficient-form and flux-load derivative bounds, and a common estimate for the inverse at zero shift.

**Conclusion.** All prescribed price derivatives of the full light zero-trace solution are bounded by one multiple of the source budget, simultaneously at each price center and duration.

**Formal proof.** Use the translated physical equation and smooth dependence of the orbit, then apply the uniform derivative estimate for affine zero-trace evolution operators.

**Scope.** The budget is for the finite derivative order in the statement, with the displayed common input bounds.

Lean declaration `DufetelleMath.MathematicalFinance.exists_uniform_cirFullLightPhysicalPriceJet_bounds`
after `import DufetelleMath.MathematicalFinance.CIRUniformFullLightPhysicalPriceJet`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformFullLightPhysicalPriceJet.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform price jets of the centered physical CIR evolution

`dfm.finance.cir-uniform-centered-physical-price-jets` · Level B · Certified

**Hypotheses.** The physical centered inverse has a norm bound common to all price centers and time horizons under consideration. The translated coefficient and localization score jets have common bounds. The source has a bounded weak price jet.

**Conclusion.** Each prescribed price derivative of the translated centered solution is controlled in its zero-trace time graph by the source budget with a constant independent of the center and horizon.

**Formal proof.** The actual equations transport under price translation. Centering is contractive on the differentiated forms and loads. Differentiating the linear equation at each order and applying the common inverse closes the finite recurrence.

**Scope.** The estimate is for the centered time graph with the supplied common inverse budget. The two-weight assembly also uses the transfer of the rank source to the heavier weight.

Lean declaration `DufetelleMath.MathematicalFinance.exists_uniform_cirCenteredPhysicalPriceJet_bounds`
after `import DufetelleMath.MathematicalFinance.CIRUniformCenteredPhysicalPriceJet`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformCenteredPhysicalPriceJet.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform price-flux costs for zero-mean tests

`dfm.calibration.cir-flux-bands` · Level B · Certified

**Hypotheses.** A uniformly elliptic Lipschitz coefficient has a spatial derivative uniformly s-Hölder, 1/2 < s < 1. The test is smooth, compactly supported, of mean zero and has bounded absolute mass and first absolute derivative moment.

**Conclusion.** For every p > 1, each tested half-flux divided by the relative scale to power s has weighted p-cost at most J τ^(1-p/2) on (τ,2τ]. The constants are common to all initial price laws.

**Formal proof.** Cancel Taylor terms, apply the interior divergence estimate on nested rectangles, use Gaussian comparison and integrate over starting points by weighted Hölder.

**Scope.** This estimate applies to centered test kernels. The theorem uses a coefficient representative at every date. Morrey.representative obtains one under the almost-everywhere hypothesis.

Lean declaration `LSV.Calibration.CIR.Morrey.bands`
after `import LSV.Calibration.CIR.TaylorBands`. [Lean source](../LSV/Calibration/CIR/TaylorBands.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform restriction of weighted CIR price pivots to unit bands

`dfm.finance.cir-uniform-unit-price-band-restriction` · Level B · Certified

**Hypotheses.** A square-integrable field under the smooth price weight and the unit band starting at the same center.

**Conclusion.** Restriction to the unweighted band has operator norm at most exp(sqrt(2)/2). The companion theorems identify the restricted spatial and Bochner representatives.

**Formal proof.** The weight is bounded below on the unit band. Measure domination gives the L2 restriction bound, and the inclusion of the subtype preserves the restricted measure.

**Scope.** The operator acts on the unit band at the given center.

Lean declaration `DufetelleMath.MathematicalFinance.norm_cirUnitPriceBandRestriction_le`
after `import DufetelleMath.MathematicalFinance.CIRUnitPriceBandRestriction`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUnitPriceBandRestriction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform scalar gamma moment jet of a two-weight physical state

`dfm.finance.cir-paired-moment-jet` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate and time horizon, locally finite energy measures and a paired state of order n. The smooth profile ψ and matching horizontal profile ψx are square integrable under the gamma law and satisfy ψx √m = ψ almost everywhere.

**Conclusion.** A scalar time jet of order s = n + 1 realizes the gamma pairing at every date, derivative through s and price center. Its norm is bounded by max(A B, (s + 2) max(A,D) B) with profile norms A,D and paired state norm B.

**Formal proof.** Read the light graph up to order n + 1. Its pivot traces agree across centers and its local weak tests come from the physical price graph. Apply the uniform moment assembly with the paired maximum norm as the common bound.

**Scope.** The result constructs a scalar jet for each state. Bounded linear dependence and analytic composition with the two calibration coordinates are further steps.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirPairedEnergyJet_scalarMoment`
after `import DufetelleMath.MathematicalFinance.CIRPairedMomentExistence`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPairedMomentExistence.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform scalar jet of the perturbed CIR variance denominator

`dfm.finance.cir-uniform-physical-variance-denominator` · Level B · Certified

**Hypotheses.** A gamma shape above one, a positive rate, a continuous bounded factor variance perturbation and the two state moment jets.

**Conclusion.** The uniformly localized scalar family contains the sum of the two state jets and the physical gamma reference correction, with the explicit common norm budget.

**Formal proof.** The gamma moment is a continuous scalar time path. Its price-constant lift has the same trace in every band, and the compatible scalar addition yields the physical denominator increment.

**Scope.** The statement takes the two state moment jets as inputs.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirUniformPhysicalVarianceDenominatorIncrement`
after `import DufetelleMath.MathematicalFinance.CIRUniformPhysicalVarianceDenominator`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformPhysicalVarianceDenominator.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform scalar price jet of a time-varying CIR gamma moment

`dfm.finance.cir-uniform-variable-gamma-state-moment` · Level B · Certified

**Hypotheses.** Compatible bounded local time-energy jets, a smoothly represented original-gamma profile, and a matched bounded horizontal profile.

**Conclusion.** The moment has a common scalar time-price jet at all integer centers, with an explicit norm budget and exact continuous traces.

**Formal proof.** Form the scalar jet locally, identify the continuous traces by center transport, and assemble with the uniform local norm bound.

**Scope.** The gamma profile can vary in time and is common across price centers.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirUniformVariableTimeEnergyGammaMoment`
after `import DufetelleMath.MathematicalFinance.CIRUniformVariableTimeEnergyGammaMoment`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformVariableTimeEnergyGammaMoment.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform scalar price jet of the original-gamma state moment

`dfm.finance.cir-uniform-original-gamma-moment-price-jet` · Level B · Certified

**Hypotheses.** Gamma shape above one, positive rate and horizon, linked square-integrable moment profiles, local weak price derivatives and a single physical base trace across price bands.

**Conclusion.** The moment has a uniform scalar jet with an explicit norm bound. Each coordinate is the original-gamma pairing of the corresponding physical derivative.

**Formal proof.** Local compact weak tests pass to the moment pairing through cutoffs. The original-gamma pairing intertwines the change of price center. The continuous traces then assemble in the uniform scalar space.

**Scope.** The theorem acts on prescribed energy states and their weak price derivatives.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirUniformTimeEnergyScalarMomentJet`
after `import DufetelleMath.MathematicalFinance.CIRUniformTimeEnergyScalarMomentJet`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformTimeEnergyScalarMomentJet.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform scalar price time jets and common bounded representatives

`dfm.finance.cir-uniform-scalar-price-time-representatives` · Level B · Certified

**Hypotheses.** A compatible uniformly bounded family of weighted scalar price time jets.

**Conclusion.** Every lower spatial derivative has a bounded continuous price representative, continuous in time at every price.

**Formal proof.** The common observation closes the family in the uniform norm. Weak derivatives preserve compatibility. Local Sobolev bounds on the unit price bands yield the common supremum budget.

**Scope.** The representative estimate applies below the last strongly continuous spatial derivative.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirUniformScalarPriceTimeSpace_multiplier`
after `import DufetelleMath.MathematicalFinance.CIRUniformScalarPriceTimeRepresentatives`. [Lean source](../DufetelleMath/MathematicalFinance/CIRUniformScalarPriceTimeRepresentatives.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform small-time estimate for the total vertical CIR perturbation

`dfm.finance.cir-total-vertical-flux` · Level B · Certified

**Hypotheses.** The paired vertical jet assumptions with ε ≤ 1 and arbitrary paired order n. The reference before perturbation has density one in the physical energy coordinates.

**Conclusion.** The paired source has horizontal component zero and vertical component equal to the normalized current on 1+u with its actual weak derivatives. Its norm is at most C ε (√T + ‖u‖), with C = cirTotalVerticalFluxConstant ν rate ξ independent of n, T and the localization centers.

**Formal proof.** Use the constant energy representative in Bochner time to recover the factor √T. Its current has zero weak price derivative. Add the paired fluctuation jet, assemble both source components and estimate the explicit maximum of the two weights.

**Scope.** This bound concerns the additional vertical factor current. It does not assert analytic dependence of the complete calibrated branch.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirTotalVerticalFlux_small`
after `import DufetelleMath.MathematicalFinance.CIRSmallVerticalFlux`. [Lean source](../DufetelleMath/MathematicalFinance/CIRSmallVerticalFlux.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform starting inequality for the dynamic CIR criterion

`dfm.calibration.cir-initial-inequality` · Level B · Certified

**Hypotheses.** Spatially Lipschitz correlation, finite exponential price and second factor moments, nonnegative factor, integer power at least two. The targets have common ellipticity and price Lipschitz constants and individually bounded weak second price derivatives.

**Conclusion.** There are two common positive constants. For every such target one obtains a calibrated weak solution and limiting gradients with N bounded by the first constant plus the second times the signed score pairing.

**Formal proof.** Use quadratic confinement, the scalar score bands, the weak limit of the logarithms and the CIR second moment from the Laplace transform.

**Scope.** This is (10.1). Bounding the remaining signed pairing uniformly needs the dynamic argument.

Lean declaration `LSV.Calibration.CIR.Quadratic.uniform`
after `import LSV.Calibration.CIR.QuadraticConstruction`. [Lean source](../LSV/Calibration/CIR/QuadraticConstruction.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform stationary local CIR inverse on the physical price path

`dfm.finance.cir-stationary-local-price-path-inverse-budget` · Level B · Certified

**Hypotheses.** Fixed stationary gamma shape above one, positive rate, either stationary weight, continuous physical price coefficient paths with a common bounded envelope and a local Gårding estimate.

**Conclusion.** The physical local evolution with the actual stationary vertical score has an inverse norm bounded uniformly on covered price centers and initial time intervals.

**Formal proof.** Use the contractive scalar price lift at the selected weight and the norm bound of the stationary vertical log-score. Apply the local Bochner Gårding inverse with the common physical coefficient envelope.

**Scope.** The estimate assumes a local Gårding inequality and concerns the local operator with the rank term moved to the source.

Lean declaration `DufetelleMath.MathematicalFinance.cirStationaryLocalPricePathInverse_uniform_bound`
after `import DufetelleMath.MathematicalFinance.CIRStationaryLocalPricePathUniformInverse`. [Lean source](../DufetelleMath/MathematicalFinance/CIRStationaryLocalPricePathUniformInverse.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform strong price jets of the physical compensated CIR coefficients

`dfm.finance.cir-compensated-physical-coefficient-orbit-envelope` · Level B · Certified

**Hypotheses.** Positive CIR parameters, gamma shape above one, and stationary initial-price tail parameter at least one.

**Conclusion.** The six compensated physical coefficient orbits have bounded strong jets through any given finite order, uniformly in center, horizon, and either factor weight.

**Formal proof.** Identify the drift, covariance, and reaction with polynomial functions of the Gaussian relative derivatives. Use the signed score estimate and invariance of the vertical test score.

**Scope.** The bound controls the physical coefficient orbits used in the evolution estimates.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCompensatedGaussianPhysicalOrbitEnvelope`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalOrbitEnvelope`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalOrbitEnvelope.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform time-price square budget from unit price bands

`dfm.finance.cir-mixed-time-price-band-localization` · Level B · Certified

**Hypotheses.** A strongly measurable field on time and price and a common square-integral bound on all unit price cylinders.

**Conclusion.** The time-price square norm under every smooth price weight obeys the same explicit geometric bound.

**Formal proof.** Tonelli reduces the time-price claim to the scalar unit-band localization estimate. The two orientations of the mixed band product retain their scalar-vector representatives almost everywhere.

**Scope.** The estimate acts on the stated field and its unit-band bounds.

Lean declaration `DufetelleMath.MathematicalFinance.eLpNorm_cirPriceBandTime_le_of_unit_bands`
after `import DufetelleMath.MathematicalFinance.CIRTimePriceLocalization`. [Lean source](../DufetelleMath/MathematicalFinance/CIRTimePriceLocalization.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform time-price-factor localization from mixed Bochner norms

`dfm.finance.cir-mixed-bochner-time-price-factor-localization` · Level B · Certified

**Hypotheses.** A measurable physical field with a common square norm for its time, price, and factor Bochner sections on the unit price bands.

**Conclusion.** The joint square norm at every smooth price center is bounded using one summable geometric coefficient.

**Formal proof.** Fubini identifies the local Bochner square norm with the physical square integral. Geometric time-price localization controls all smooth price weights.

**Scope.** The estimate starts with compatible local physical representatives and common local bounds.

Lean declaration `DufetelleMath.MathematicalFinance.eLpNorm_cirTimePriceFactor_le_of_bochner_unit_bands`
after `import DufetelleMath.MathematicalFinance.CIRTimePriceFactorLocalization`. [Lean source](../DufetelleMath/MathematicalFinance/CIRTimePriceFactorLocalization.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform two-weight order-zero inverse at the stationary initial-price reference

`dfm.finance.cir-stationary-initial-price-uniform-paired-inverse` · Level B · Certified

**Hypotheses.** Gamma shape above one, positive rate and volatility parameter, the stationary initial-price tail parameter at least one, a strict correlation cap, a common first derivative budget and variance below the common positive threshold.

**Conclusion.** The complete light and local heavy inverses and the compatible paired solution are bounded independently of center and initial subinterval below a fixed maximum horizon.

**Formal proof.** The stationary physical coefficients have common envelopes and Gårding constants. The scalar and centered light blocks give the complete light inverse. Matching the heavy local solve with the light source identifies the physical state.

**Scope.** The estimate covers order-zero evolution at the stationary initial-price reference.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirStationaryInitialPriceUniformPairedBudget`
after `import DufetelleMath.MathematicalFinance.CIRStationaryInitialPriceUniformPairedBudget`. [Lean source](../DufetelleMath/MathematicalFinance/CIRStationaryInitialPriceUniformPairedBudget.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform weighted bounds for both smoothed price flux terms

`dfm.calibration.cir-uniform-flux` · Level B · Certified

**Hypotheses.** Common ellipticity and regularity bounds, a spatial derivative with Hölder exponent strictly between zero and one and an integer power greater than one.

**Conclusion.** Both scaled errors in (17) have bounded moments at all dyadic scales.

**Formal proof.** Use the uniform flux modulus on each time band and join the smoothed fields and their spatial derivatives.

**Scope.** The estimates here concern dyadic price scales.

Lean declaration `LSV.Calibration.CIR.Morrey.lemma_three`
after `import LSV.Calibration.CIR.GainFields`. [Lean source](../LSV/Calibration/CIR/GainFields.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform weighted dissipation up to the initial date without a Feller condition

`dfm.calibration.cir-weighted-uniform` · Level B · Certified

**Hypotheses.** Elliptic Lipschitz price target, bounded Borel correlation with a strict gap, nonnegative initial factor with moment b > 1 + 1/min(ν,1).

**Conclusion.** One scalar coupling and one bound work for every rank, test family and positive penalty in the moment evolution, including the total weighted dissipation in (5.3).

**Formal proof.** Integrate the corrected generator against the price law. Absorb the score source by the Lyapunov penalty and pass to zero in the discounted energy estimate.

**Scope.** The finite-rank solutions still require compactness and identification to yield a calibrated path law.

Lean declaration `LSV.Calibration.CIR.weighted_uniform`
after `import LSV.Calibration.CIR.WeightedUniform`. [Lean source](../LSV/Calibration/CIR/WeightedUniform.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Unique frozen diffusion on the compensated CIR market branch

`dfm.finance.cir-compensated-frozen-branch` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one, positive variance below the order-independent minimum of the local cap and the correlation cap, finite jet index n ≥ 2.

**Conclusion.** One correlation is fixed across all market perturbations. The path law used for signed product prices and their adjoints carries an SDE realization with correlated Brownian motions and the calibrated forward marginals. IsCIRFrozenLaw.unique identifies the law of every positive weak solution with those prescribed coefficients and initial joint distribution.

**Formal proof.** Transfer the physical first moment to the path occupation. Extend only the variance coefficients off the positive domain and reconstruct the correlated noise on the path law. Restore the original integrands, rotate the correlated pair, realize two solutions over common inputs and use triangular pathwise uniqueness.

**Scope.** The full horizon is allowed. The uniqueness statement compares positive solutions of the fixed SDE.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_frozenBranch`
after `import DufetelleMath.MathematicalFinance.CIRFrozenBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFrozenBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unique frozen diffusion on the stationary CIR market branch

`dfm.finance.cir-stationary-frozen-branch` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν above one, positive rate and volatility of volatility, b above one and positive variance below the stationary cap. Order s ≥ 4, pointwise time continuity of correlation, strict uniform bound below one in absolute value and bounded price derivatives through order s+3.

**Conclusion.** One correlation is fixed across all market perturbations. The path law used for signed product prices and their adjoints carries an SDE realization with correlated Brownian motions and the calibrated forward marginals. IsCIRFrozenLaw.unique identifies the law of every positive weak solution with those prescribed coefficients and initial joint distribution.

**Formal proof.** Transfer the physical first moment to the path occupation. Extend only the variance coefficients off the positive domain and reconstruct the correlated noise on the path law. Restore the original integrands, rotate the correlated pair, realize two solutions over common inputs and use triangular pathwise uniqueness.

**Scope.** The duration and market radius may depend on the order. The variance cap remains unchanged. The uniqueness statement compares positive solutions of the fixed SDE.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_frozenBranch`
after `import DufetelleMath.MathematicalFinance.CIRFrozenBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFrozenBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unique positive evolution for all finite CIR marking schedules

`dfm.finance.cir-band-evolution` · Level B · Certified

**Hypotheses.** Shape ν above one, positive rate, a light band with a marked price adjoint at the given market and a measurable selection of observation times.

**Conclusion.** One family of bounded linear operators agrees with every variational realization on each ordered interval. It is the identity on the diagonal, preserves nonnegativity and composes exactly across intermediate times.

**Formal proof.** Test a single mark equal to one. The five physical fields determine the time form independently of the chosen realization. Restriction of the continuous pivot trace at an intermediate date then gives uniqueness and composition, including zero duration.

**Scope.** These are operators on the pivot of relative densities. A continuous path law and probabilistic transition kernels require separate arguments.

Lean declaration `DufetelleMath.MathematicalFinance.HasCIRBandPriceAdjoint.evolution`
after `import DufetelleMath.MathematicalFinance.CIRBandEvolution`. [Lean source](../DufetelleMath/MathematicalFinance/CIRBandEvolution.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniqueness for calibrated solutions with the same conditional mean

`dfm.calibration.cir-prescribed-mean` · Level B · Certified

**Hypotheses.** A calibrated reference law with unweighted root dissipation on each positive time strip, Lipschitz spatial correlation with a uniform gap, and a fixed driver convention. Competitors have the same initial law, scalar price law and conditional mean almost everywhere for the price occupation measure.

**Conclusion.** Pathwise comparison on a common completed basis, uniqueness of the joint law of inputs and paths, and strong realization.

**Formal proof.** The deterministic error costs depend on the joint law only through q and qM. Pull the same estimates back under both laws, compare factors and prices, then recover every solution by the reference solution map.

**Scope.** The competing law needs no dissipation estimate. Nonlinear uniqueness across different mean fields remains open.

Lean declaration `LSV.Calibration.CIR.Reference.Curve.proposition_four`
after `import LSV.Calibration.CIR.PrescribedMean`. [Lean source](../LSV/Calibration/CIR/PrescribedMean.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniqueness for the two physical zero-trace CIR flux equations

`dfm.finance.cir-physical-paired-flux-solve-uniqueness` · Level B · Certified

**Hypotheses.** Invertible complete light and local heavy diagonal evolutions with matching physical normalized flux data.

**Conclusion.** Any pair satisfying the two physical equations equals the paired solve map at the original flux.

**Formal proof.** Injectivity fixes the light component. Substitution fixes the projected rank load and injectivity then fixes the heavy component.

**Scope.** Uniqueness is stated for the two order-zero equations and their given diagonal inverses.

Lean declaration `DufetelleMath.MathematicalFinance.cirPhysicalPairedSolve_unique`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalPairedSolveUnique`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalPairedSolveUnique.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unit physical mass for the analytic compensated CIR market branch

`dfm.finance.cir-compensated-market-probability` · Level B · Certified

**Hypotheses.** Positive horizon, shape ν > 1, positive rate and volatility of volatility, b > 1, positive reference variance below the common compensated cutoff, n ≥ 2. The compensated correlation stays fixed. The scalar market domain is continuous in time with price regularity W^{n+3,∞}.

**Conclusion.** At every date on every positive initial interval, the analytic branch defines a probability with density 1 + u relative to the current compensated price and gamma product. The perturbation is integrable with integral zero. At time zero the measure is the unperturbed product.

**Formal proof.** Test the light equation against the ratio of the current Gaussian price density to the central band weight. Its time derivative cancels the reaction in the dual pairing and both fluxes vanish against this test. Use the continuous trace and nonnegativity of the market branch.

**Scope.** These are one-time probabilities. Identification with a weak diffusion law and the marked price problem remain separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_probabilityMarketBranch`
after `import DufetelleMath.MathematicalFinance.CIRMassMarketBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMassMarketBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unit physical mass on the stationary reference CIR market branch

`dfm.finance.cir-stationary-market-probability` · Level B · Certified

**Hypotheses.** Shape ν > 1, positive rate and volatility of volatility, b > 1, positive horizon, s ≥ 4. Correlation is continuous in time at each price, bounded by r < 1 with bounded price derivatives through s + 3. Positive reference variance below the common stationary cutoff.

**Conclusion.** For a common positive duration and market ball, the physical law starts at the reference product and is a probability at every date on each shorter positive interval. The relative perturbation is integrable with mean zero under the product reference.

**Formal proof.** The stationary price density divided by the central weight cancels the price score. The factor derivative and the reaction vanish. Zero initial trace gives zero mass pairing throughout, then nonnegativity gives normalization.

**Scope.** No vanishing price marginal of the perturbation is assumed. The scalar evolution, weak path law and marked prices require further results.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_probabilityMarketBranch`
after `import DufetelleMath.MathematicalFinance.CIRMassMarketBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMassMarketBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unit-band Sobolev estimate for the normalized CIR moment

`dfm.finance.cir-normalized-moment-unit-band-sobolev` · Level B · Certified

**Hypotheses.** The state belongs to the physical stationary CIR graph with either factor weight and the original gamma shape is greater than one.

**Conclusion.** The normalized gamma moment has an absolutely continuous representative and a uniform price supremum estimate on the unit band, using the physical state and horizontal jet norms.

**Formal proof.** The original gamma projection has its weak price derivative in the weighted pivot. A uniform lower density bound on the unit band converts the two weighted L² norms, and the absolutely continuous representative satisfies the one-dimensional primitive estimate.

**Scope.** The result concerns each spatial graph state and the given stationary price localization.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirNormalizedMoment_unitBandBound`
after `import DufetelleMath.MathematicalFinance.CIRMomentUnitInterval`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMomentUnitInterval.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unweighted CIR dissipation under the temporal score condition

`dfm.calibration.cir-plain-uniform` · Level B · Certified

**Hypotheses.** Elliptic Lipschitz price target, spatially Lipschitz correlation with a strict gap, temporal score (T) and integrable nonnegative initial factor.

**Conclusion.** A common coupling and smooth superlinear potential yield (6.7) uniformly in rank and penalty for each integer power at least two.

**Formal proof.** Apply the signed inequality, absorb the temporal score term using the inverse-mean estimate, and use the discounted bound with the initial energy estimate.

**Scope.** This is the temporal score case. The alternative spatial regularity criterion requires its own argument.

Lean declaration `LSV.Calibration.CIR.plain_uniform`
after `import LSV.Calibration.CIR.PlainUniform`. [Lean source](../LSV/Calibration/CIR/PlainUniform.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Unweighted strip dissipation of the limiting CIR roots

`dfm.calibration.cir-regular-energy` · Level B · Certified

**Hypotheses.** A selected joint limit, a finite initial factor second moment, a canonical target price density and uniformly bounded regularized energies.

**Conclusion.** The two physical roots have weak derivatives of finite unweighted energy on every positive-time strip.

**Formal proof.** Extract almost everywhere convergence of price densities and use reciprocal tests converging strongly in L² on interior boxes. Pair them with the bounded scaled gradients and identify the weak derivatives.

**Scope.** This estimate concerns the selected limit and gives no bound independent of the left endpoint of the strip.

Lean declaration `LSV.Calibration.CIR.Regularization.Family.Narrow.Joint.strip_energy`
after `import LSV.Calibration.CIR.FamilyEnergy`. [Lean source](../LSV/Calibration/CIR/FamilyEnergy.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Vanishing of the centered light CIR form on factor-constant tests

`dfm.finance.cir-centered-form-constant-test` · Level B · Certified

**Hypotheses.** The stationary gamma shape exceeds one and the rate is positive. The state lies in the closed light graph with zero original gamma marginal. The bounded coefficients depend on price alone.

**Conclusion.** The physical linearized spatial form of the centered state pairs to zero with each factor-constant test lift in the closed graph.

**Formal proof.** Lift the original gamma mean by taking the energy limit of compact factor cutoffs. Use the zero gamma mean of the physical horizontal current and the state to integrate the horizontal and reaction terms against the lifted test.

**Scope.** The form pairing in this statement uses the light weight with zero factor score.

Lean declaration `DufetelleMath.MathematicalFinance.cirLinearizedSpatialForm_light_constantTest_zero`
after `import DufetelleMath.MathematicalFinance.CIRCenteredFormConstantTest`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCenteredFormConstantTest.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Variational characterization of the two conditional CIR entropies

`dfm.calibration.cir-gibbs` · Level B · Certified

**Hypotheses.** A conditional slice under either weight. Competitors have unit mass, are nonnegative and have integrable net reward.

**Conclusion.** The normalized probability attains the log partition and is the unique maximizer up to null sets.

**Formal proof.** Integrate the relative entropy gap with a zero-mass correction. Recover the multiplier from the unit mass of the original density.

**Scope.** Uniqueness concerns the conditional optimization for a fixed dual field.

Lean declaration `LSV.Calibration.CIR.Slice.optimality`
after `import LSV.Calibration.CIR.Optimality`. [Lean source](../LSV/Calibration/CIR/Optimality.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Vertical CIR generator on the closed light energy graph

`dfm.finance.cir-closed-vertical-generator-adjoint` · Level B · Certified

**Hypotheses.** The CIR shape and gamma rate are positive. The density lies in the closed light energy graph. The joint price-factor test is smooth and compactly supported.

**Conclusion.** Testing the physical vertical CIR generator against the density gives the negative of its closed vertical gradient flux pairing. The test can be nonzero at the degenerate edge.

**Formal proof.** Apply the gamma derivative identity in every factor fibre on the interior test core and extend the two L² pairings by continuity on the closed graph.

**Scope.** The identity concerns the stationary vertical CIR contribution at the light factor weight.

Lean declaration `DufetelleMath.MathematicalFinance.integral_cirClosedVerticalGenerator_eq_flux`
after `import DufetelleMath.MathematicalFinance.CIRClosedVerticalGenerator`. [Lean source](../DufetelleMath/MathematicalFinance/CIRClosedVerticalGenerator.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Vertical Hardy bounds in the closed CIR energy graph

`dfm.finance.cir-closed-energy-hardy` · Level B · Certified

**Hypotheses.** The gamma shape exceeds one and the rate is positive. Either stationary pivot weight is allowed at any real price-band center.

**Conclusion.** Multiplication of the state by the square root of the factor or its inverse maps the energy graph continuously to its square-integrable pivot, with explicit separate mass and vertical-energy costs.

**Formal proof.** Apply the one-dimensional gamma bounds on each price slice of the compact core. Approximate in the closed graph and pass to the weighted square integral via convergence in measure and Fatou’s lemma.

**Scope.** The estimate is spatial. It supplies the factor weights in lower-order flux estimates.

Lean declaration `DufetelleMath.MathematicalFinance.cirClosedEnergyGraph_hardy_multiplier`
after `import DufetelleMath.MathematicalFinance.CIRWeightedHardy`. [Lean source](../DufetelleMath/MathematicalFinance/CIRWeightedHardy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Vertical energy of the fixed-pivot transformation for a moving CIR tilt

`dfm.finance.cir-moving-vertical-form-tail-control` · Level B · Certified

**Hypotheses.** The CIR shape is greater than one. The state belongs to the closed light graph. The derivative of the tilt satisfies the rate-dependent vertical tail condition.

**Conclusion.** The transformed light vertical form controls the original gradients up to an explicit scalar budget. The opposite derivatives introduce the stated quadratic factor-mass correction.

**Formal proof.** Write the compensated gradient as a closed graph operator. Pair the opposite shifted gradients, cancel their mixed terms and absorb the factor potential by the gamma Hardy estimate.

**Scope.** The estimate controls the vertical portion of the moving linearized form.

Lean declaration `DufetelleMath.MathematicalFinance.cirMovingLightVerticalForm_tail_control`
after `import DufetelleMath.MathematicalFinance.CIRMovingVerticalFormDiagonal`. [Lean source](../DufetelleMath/MathematicalFinance/CIRMovingVerticalFormDiagonal.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Vertical factor current on both physical CIR price jets

`dfm.finance.cir-paired-vertical-jet` · Level B · Certified

**Hypotheses.** Shape ν above one, positive rate, T ≥ 0 and locally finite energy measures on both weights. The drift and volatility increments are smooth for positive factors. They and the Euler derivative of the volatility increment are pointwise continuous in time and bounded in absolute value by ε.

**Conclusion.** For any paired order n the normalized vertical current on the fluctuation has compatible weak price jets through n+1 on the light weight and n on the heavy weight. Both budgets are at most cirFactorCurrentBound ν rate ξ ε times the paired energy norm.

**Formal proof.** Restriction between weights and changes of price center preserve the state and both gradients almost everywhere. Apply the bounded physical current at each center to all weak price coordinates, then transport its component formula.

**Scope.** The input is the fluctuation. The equilibrium contribution is treated in the full vertical flux.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirTwoWeightVerticalJet`
after `import DufetelleMath.MathematicalFinance.CIRPairedVerticalJet`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPairedVerticalJet.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak calibration for CIR without the Feller condition

`dfm.calibration.cir-weak-weighted` · Level B · Certified

**Hypotheses.** An elliptic spatially Lipschitz price target, bounded Borel correlation strictly inside the unit interval, a nonnegative initial factor of moment order b > 1 + 1/min(ν,1) and integrable initial exponential price.

**Conclusion.** There is a continuous weak solution with the prescribed initial and price laws, exact conditional mean, a true exponential martingale, zero boundary occupation and a spacetime density.

**Formal proof.** Apply superposition to the selected curve, identify the occupation measure and reconstruct both correlated Brownian motions using auxiliary coefficients on a set of zero occupation.

**Scope.** The path may hit zero. This statement gives properties (a) through (d), without a strong realization.

Lean declaration `LSV.Calibration.CIR.weak_weighted`
after `import LSV.Calibration.CIR.WeakExistence`. [Lean source](../LSV/Calibration/CIR/WeakExistence.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Weak calibration for an integrable CIR factor under the time score condition

`dfm.calibration.cir-weak-plain` · Level B · Certified

**Hypotheses.** The elliptic target and spatial correlation hypotheses, condition (T), nonnegative integrable initial factor and integrable initial exponential price.

**Conclusion.** For every integer m ≥ 2, an unweighted approximation sequence has a limit supporting an exactly calibrated weak solution.

**Formal proof.** Use the unweighted energy estimate, common compactness, superposition and the physical conditional mean.

**Scope.** Uses the temporal score condition. The alternative spatial regularity criterion and strong realization require separate arguments.

Lean declaration `LSV.Calibration.CIR.weak_plain`
after `import LSV.Calibration.CIR.WeakExistence`. [Lean source](../LSV/Calibration/CIR/WeakExistence.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Weak derivative of the normalized CIR factor moment

`dfm.finance.cir-closed-factor-moment-weak-derivative` · Level B · Certified

**Hypotheses.** The gamma shape exceeds one and the rate is positive. The state belongs to the closed energy graph at either weight.

**Conclusion.** The normalized gamma moment of the price derivative is the distributional price derivative of the normalized moment of the density.

**Formal proof.** Pair the density and horizontal energy coordinates against square-integrable gamma profiles. The moment derivative commutes on compact smooth tests. Remove the positive price weight on each test and extend the pairing by density.

**Scope.** The statement concerns the stationary spatial graph. Time regularity and the full coupled evolution require additional estimates.

Lean declaration `DufetelleMath.MathematicalFinance.cirClosedEnergyFactorMoment_price_weak`
after `import DufetelleMath.MathematicalFinance.CIRPhysicalFluxMaps`. [Lean source](../DufetelleMath/MathematicalFinance/CIRPhysicalFluxMaps.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak evolution of exp–OU fibre moments

`dfm.finance.expou-fibre-moment-evolution` · Level B · Certified

**Hypotheses.** The canonical joint path law solves the compact-test martingale problem with the stated homogeneous factor coefficients. The strike leverage and the prescribed strike test and its first two derivatives are bounded. The factor path supremum has an integrable Gaussian envelope.

**Conclusion.** The strike pairing against any tree weight follows the integrated weak evolution with the three exact generator terms, preserving the original joint law.

**Formal proof.** The polynomial–exponential tree closes under all three generator operators. Gaussian domination for their weights extends compact Dynkin tests by localization and integration in time.

**Scope.** Classical density regularity, physical calendar jets and quantitative stochastic variations require further arguments.

Lean declaration `DufetelleMath.MathematicalFinance.expOUFibreMoment_weak_evolution`
after `import DufetelleMath.MathematicalFinance.ExpOUFibreHierarchy`. [Lean source](../DufetelleMath/MathematicalFinance/ExpOUFibreHierarchy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak forward equation for the compensated Gaussian CIR product

`dfm.finance.cir-compensated-gaussian-tensor-weak-equation` · Level B · Certified

**Hypotheses.** Positive CIR parameters, positive constant variance and time, and compact smooth price and positive-interior factor tests.

**Conclusion.** The compensated product law satisfies the weak forward equation for tensor tests, with the original horizontal, vertical and mixed contributions.

**Formal proof.** The scalar heat current is integrated by parts in price. The gamma compensation and stationary factor current are integrated by parts in the positive interior, and the separated terms give the tested equation.

**Scope.** The theorem states the weak equation on compact tensor tests at positive time.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussianProduct_tensorWeakEquation`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianTensorWeakEquation`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianTensorWeakEquation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak forward law at the compensated Gaussian CIR reference

`dfm.finance.cir-compensated-gaussian-physical-forward-law` · Level B · Certified

**Hypotheses.** Positive CIR and price-variance parameters, tail parameter at least one, a positive date, and a smooth compact test supported at strictly positive factor values.

**Conclusion.** The test expectation under the compensated product law has a time derivative given by the full two-coordinate physical generator, including the mixed covariance.

**Formal proof.** Compact price and factor slices admit integration by parts. The normalized price density and current give the horizontal and crossed flux identity, and a common integrable bound differentiates the test expectation.

**Scope.** The weak identity concerns the compensated product reference and interior tests at positive dates.

Lean declaration `DufetelleMath.MathematicalFinance.hasDerivAt_cirCompensatedGaussianJointLaw_forward`
after `import DufetelleMath.MathematicalFinance.CIRCompensatedGaussianPhysicalForwardLaw`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCompensatedGaussianPhysicalForwardLaw.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak physical forward equation under compensated Gaussian perturbations

`dfm.finance.cir-compensated-forward-perturbed-markets` · Level B · Certified

**Hypotheses.** The hypotheses of the compensated perturbed generator theorem. The same positive variance cap and any order n at least two apply on the prescribed horizon.

**Conclusion.** The analytic solution, its probability curve starting at the prescribed product, and the five physical coefficients satisfy the joint weak forward equation for every smooth compact test on the plane. The generator integral is absolutely integrable in time and its primitive gives the change in the test expectation at every date.

**Formal proof.** Freeze the factor for the horizontal adjoint. For the factor adjoint use interior graph tests multiplied by the variance increment, then close the graph using the bounded Euler derivative. On moving probes the three extra currents recover the physical generator. Pair with the same pivot trace and integrate in time.

**Scope.** The result is a statement on time marginals. A path law and the analytic pricing conclusions under perturbations are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.cirCompensatedGaussian_forwardPerturbedMarkets`
after `import DufetelleMath.MathematicalFinance.CIRForwardPerturbedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRForwardPerturbedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak physical forward equation under stationary reference perturbations

`dfm.finance.cir-stationary-forward-perturbed-markets` · Level B · Certified

**Hypotheses.** The stationary perturbed generator hypotheses with s at least four, pointwise continuity in time of the prescribed correlation and the same order-independent variance threshold.

**Conclusion.** On every positive initial interval of the common local duration, the projected perturbed probability curve solves the joint weak forward equation for the physical drift and covariance. Compact tests may meet the factor boundary. The identity holds at every time including the initial date.

**Formal proof.** Read the full scalar profiles and both derivatives in the three source terms on a common light band. Shift the dual derivative by this extra source in the signed moving equation. The horizontal and mixed adjoints differentiate only in price. The vertical adjoint uses the bounded Euler derivative of the factor diffusion increment.

**Scope.** The positive duration can depend on the order. The weak equation does not establish a perturbed path law or its pricing identities.

Lean declaration `DufetelleMath.MathematicalFinance.cirPointwiseStationary_forwardPerturbedMarkets`
after `import DufetelleMath.MathematicalFinance.CIRForwardPerturbedBranches`. [Lean source](../DufetelleMath/MathematicalFinance/CIRForwardPerturbedBranches.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak price derivative from bounded differences in the Bochner CIR graph

`dfm.finance.cir-bochner-price-derivative-closure` · Level B · Certified

**Hypotheses.** The time-square-integrable state belongs to the closed stationary CIR energy graph. Its forward horizontal difference quotients are uniformly bounded in that Bochner graph near zero.

**Conclusion.** A state of the same norm bound exists in the Bochner graph and realizes the weak price derivative against every compact interior test as an identity of time classes.

**Formal proof.** Move the price translation to the divided test, take the pointwise test limit by dominated convergence, and use weak compactness in the Bochner Hilbert space.

**Scope.** The uniform bound on the difference quotients is a hypothesis.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirBochnerPriceDerivative_of_differenceBound`
after `import DufetelleMath.MathematicalFinance.CIRBochnerPriceDerivative`. [Lean source](../DufetelleMath/MathematicalFinance/CIRBochnerPriceDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak price derivative in the centered CIR zero-trace time graph

`dfm.finance.cir-centered-zero-trace-price-derivative` · Level B · Certified

**Hypotheses.** The stationary CIR shape exceeds one and the centered time graph differences have a uniform first-order norm bound at the specified weight.

**Conclusion.** The weak price derivative is an element of the centered zero-trace time graph of at most the same norm bound and satisfies all compact interior distributional price tests.

**Formal proof.** Use the centered graph translation and mass transposition, take a weak subsequence of the differences in both Bochner coordinates, and identify the scalar tests by the transposed compact-test difference limit.

**Scope.** Uniform bounds on the entire graph difference are supplied by the caller.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirCenteredZeroTraceTimeGraph_priceDerivative`
after `import DufetelleMath.MathematicalFinance.CIRTimeGraphPriceDerivative`. [Lean source](../DufetelleMath/MathematicalFinance/CIRTimeGraphPriceDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak price derivative of the continuous physical CIR moment trace

`dfm.finance.cir-continuous-factor-moment-price-derivative` · Level B · Certified

**Hypotheses.** The original-gamma profile is square-integrable. The physical zero-trace time graph has a strong price translation derivative.

**Conclusion.** The moments of the state and its price derivative have continuous price-pivot traces and satisfy the ordinary weak price derivative identity at every time.

**Formal proof.** The original-gamma moment commutes with price translations. Weighted compact test pairings identify the spatial distributional derivative in the time Bochner class, and continuity extends the identity to each time.

**Scope.** The result uses the stationary original gamma moment and assumes a graph price derivative.

Lean declaration `DufetelleMath.MathematicalFinance.exists_cirContinuousFactorMomentDerivativePair`
after `import DufetelleMath.MathematicalFinance.CIRFactorMomentTracePriceDerivative`. [Lean source](../DufetelleMath/MathematicalFinance/CIRFactorMomentTracePriceDerivative.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak scalar products of the physical CIR square-root-factor trace

`dfm.finance.cir-heavy-fibre-orbit-weak-product` · Level B · Certified

**Hypotheses.** A positive horizon, a CIR gamma shape above one, a scalar weak price jet and consecutive derivatives of the heavy time-energy price orbit.

**Conclusion.** The observed product trace satisfies the weak Leibniz identity at each date for all compact price tests and all Hilbert fibre observations.

**Formal proof.** The physical heavy orbit gives the weak derivative of each fibre pairing. Apply the observed scalar-vector product rule to the two weak jets.

**Scope.** The product rule concerns the continuous pivot trace recovered in the light factor pivot.

Lean declaration `DufetelleMath.MathematicalFinance.cirHeavyFibreOrbitProduct_weakTest`
after `import DufetelleMath.MathematicalFinance.CIRHeavyFibreOrbitProductWeakTests`. [Lean source](../DufetelleMath/MathematicalFinance/CIRHeavyFibreOrbitProductWeakTests.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weak-test transfer from the heavy CIR weight to the light weight

`dfm.finance.cir-heavy-to-light-weak-test` · Level B · Certified

**Hypotheses.** The factor has the stationary gamma weight with shape exceeding one. The test is smooth and compactly supported in the positive-factor interior.

**Conclusion.** The heavy local current pairing with the test divided by one plus the factor equals the light local pairing with the original test.

**Formal proof.** Divide the compact test by the heavy weight. The derivative term cancels its vertical score, and multiplying the heavy measure by the reciprocal weight recovers the light measure.

**Scope.** This identity concerns spatial weak tests and their reaction term.

Lean declaration `DufetelleMath.MathematicalFinance.cirHeavyDividedInteriorTest_localPairing`
after `import DufetelleMath.MathematicalFinance.CIRHeavyWeakTestWeight`. [Lean source](../DufetelleMath/MathematicalFinance/CIRHeavyWeakTestWeight.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Weighted CIR potential with two-sided drift control

`dfm.calibration.cir-weighted-potential` · Level B · Certified

**Hypotheses.** Positive CIR parameters, nonnegative initial factor and finite moment of order b strictly above 1 + 1/min(ν,1).

**Conclusion.** One choice of α and j gives a superlinear integrable potential, a negative drift at both ends and the required sublinear exponent.

**Formal proof.** Compute the power generator exactly. The singular negative coefficient is proportional to (1−α)(ν−α) and the negative polynomial drift controls the other end.

**Scope.** This is a sufficient moment hypothesis for the potential. Necessity for calibration is not asserted.

Lean declaration `LSV.Calibration.CIR.weighted_potential`
after `import LSV.Calibration.CIR.WeightedGrowth`. [Lean source](../LSV/Calibration/CIR/WeightedGrowth.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Weighted CIR price dissipation under the scalar price law

`dfm.calibration.cir-weighted-price` · Level B · Certified

**Hypotheses.** A weighted reconstruction at positive temperature and a price section where the weak derivative of aq is qJ minus aq. Such sections have full time measure under the scalar equation.

**Conclusion.** The pure price contribution equals the expectation of minus a times the two centered squares over two, plus J times the weighted centering constant over two.

**Formal proof.** Differentiate a size-biased expectation, establish a compact C¹ current, and integrate its product with aq by parts. Apply both centering identities.

**Scope.** Only the pure price part of the full generator is evaluated here.

Lean declaration `LSV.Calibration.CIR.Score.weighted_price`
after `import LSV.Calibration.CIR.PriceParts`. [Lean source](../LSV/Calibration/CIR/PriceParts.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Weighted coefficient control under the conditional factor law

`dfm.calibration.relative-coefficient-control` · Level B · Certified

**Hypotheses.** The weighted V5 coefficient bounds hold. The conditional law has a density on the interval and a finite R moment. The power is strictly between one and the threshold.

**Conclusion.** The normalized mean is positive. Its relative weight has mean one and the entire weighted coefficient cost is integrable with expectation bounded by a constant times the R moment.

**Formal proof.** Normalize on a compact segment. Apply Jensen with two factor draws, reversing the draws for the inverse diffusion bound.

**Scope.** The estimate is on a conditional fibre at almost every time and price. Existence of a path law requires further arguments.

Lean declaration `LSV.Calibration.V5.Bounds.coefficient_control`
after `import LSV.Calibration.V5.Coefficients`. [Lean source](../LSV/Calibration/V5/Coefficients.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Weighted comparison at a fixed conditional mean for arbitrary calibrated CIR laws

`dfm.calibration.cir-weighted-prescribed-mean` · Level B · Certified

**Hypotheses.** A calibrated weak solution with weighted strip energy and correlation Lipschitz in price. On each strip assume compensated mass decay (C) along a sequence or conditional mass decay (8.5) with exponent at least two thirds.

**Conclusion.** The reference law has a strong realization. Calibrated solutions with the same conditional mean, price law and initial law coincide for common inputs and have the same joint input and path law.

**Formal proof.** Estimate the loss and motion of the compensated root using the physical density. At the endpoint bound truncated reciprocal moments on geometric shells. Apply the comparison by approximation with costs shared by all competitors at this mean.

**Scope.** The comparison fixes the conditional mean almost everywhere with respect to the price occupation measure. It does not imply uniqueness for arbitrary calibrated laws with different means.

Lean declaration `LSV.Calibration.CIR.Reference.Curve.theorem_three`
after `import LSV.Calibration.CIR.CurveWeightedCriteria`. [Lean source](../LSV/Calibration/CIR/CurveWeightedCriteria.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Weighted energy of the normalized size-biased CIR root

`dfm.calibration.cir-root-energy` · Level B · Certified

**Hypotheses.** A fixed-temperature Gibbs variation with bounded forcing derivative and the weight y/(1+y).

**Conclusion.** The expected centered score square under the weighted size bias equals four times the weighted integral of the squared derivative of the root.

**Formal proof.** Differentiate the probability and its first moment. Subtract the logarithmic derivative of the mean and identify the centering constants.

**Scope.** An identity on finite-rank profiles. Lower semicontinuity under approximation is a further step.

Lean declaration `LSV.Calibration.CIR.Curve.root_energy`
after `import LSV.Calibration.CIR.ActualCenter`. [Lean source](../LSV/Calibration/CIR/ActualCenter.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Weighted estimate for the reciprocal biased mass (10.2)

`dfm.calibration.cir-dynamic-quotient` · Level B · Certified

**Hypotheses.** Common ellipticity and price Lipschitz bounds, a finite initial factor second moment, tuning with inverse exponent p > 2 and a sufficiently large integer time power. The selected laws satisfy (M).

**Conclusion.** For every positive epsilon, the integral of (1+J²)M/L against the weighted price law is bounded by epsilon times the total energy plus a common constant.

**Formal proof.** Use the second CIR moment, conditional Cauchy–Schwarz and the common high moments of the price score. Hölder gives the stronger bound of order N^(1/p).

**Scope.** The inverse moment condition is a hypothesis on the selected laws.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.estimate_two`
after `import LSV.Calibration.CIR.DynamicQuotient`. [Lean source](../LSV/Calibration/CIR/DynamicQuotient.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Weighted local flux and increment controls for the CIR masses

`dfm.calibration.cir-dynamic-eight` · Level B · Certified

**Hypotheses.** A quadratic construction, integrable weighted quotient (10.2), positive time slab and compact price window.

**Conclusion.** The continuous ratio and reference weight satisfy the local increment condition with a single energy majorant and the normalized flux is locally square integrable for every fixed layer.

**Formal proof.** Anchor the difference at one endpoint, differentiate after multiplying by the square root of the reference weight, and use the log derivative estimates. Transfer the flux bound (10.8) to the rectangle by the local price bounds.

**Scope.** Constants for this local argument may depend on the layer and rectangle. The time balance is separate.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.chain_budget`
after `import LSV.Calibration.CIR.DynamicEight`. [Lean source](../LSV/Calibration/CIR/DynamicEight.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Weighted summability of the extrema of rescaled scalar prices

`dfm.calibration.cir-density-cover` · Level B · Certified

**Hypotheses.** Uniformly elliptic price targets with common price Lipschitz bound, positive horizon, a price law solving the scalar equation, and a real exponent d₀ > 0.

**Conclusion.** One fixed parabolic grid covers the reduced strip. Enlarged rectangles have bounded overlap and the sum of b (b/a)^d₀ over their price density extrema is uniformly bounded in scale and initial law.

**Formal proof.** Compare pairs of points via mixture Hölder and the multiscale Gaussian bound. Average the common envelope over disjoint price cells and take extrema by closedness.

**Scope.** Backward rectangles include the final time. This is the covering part of Lemma 2.

Lean declaration `LSV.Calibration.CIR.DensityWindow.estimate_fifteen`
after `import LSV.Calibration.CIR.DensityCover`. [Lean source](../LSV/Calibration/CIR/DensityCover.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Weighted translation estimate for the true scalar price flux

`dfm.calibration.cir-flux-translation` · Level B · Certified

**Hypotheses.** Uniformly elliptic Lipschitz target family, a common spatial Hölder bound of exponent 0 < s < 1 on the price derivative at almost every date, and any real p > 1.

**Conclusion.** The pth power of the increment of G at displacement e√τ, divided by the unshifted price density to power p−1 and integrated on the strip, is bounded by C |e|^(sp) τ^(1−p/2) for small signed e.

**Formal proof.** Gaussian comparison and mixture Hölder control the ratio of translated densities. Apply the dyadic residual and derivative bounds at order 2p, transferring one residual and averaging the derivative along the price segment.

**Scope.** The bound is integrated in price and time. The displacement threshold and constant are independent of the chosen strip.

Lean declaration `LSV.Calibration.CIR.Morrey.uniform_translations`
after `import LSV.Calibration.CIR.FluxTranslation`. [Lean source](../LSV/Calibration/CIR/FluxTranslation.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Zero boundary trace of the CIR diffusion flux

`dfm.finance.cir-diffusion-flux-zero-trace` · Level B · Certified

**Hypotheses.** The gamma shape and rate are positive. The state is differentiable in the interior and has finite local gamma mass and weighted gradient energies.

**Conclusion.** The gamma diffusion flux has a zero right-hand trace at the factor boundary.

**Formal proof.** The mass and gradient energies imply integrability of the flux derivative and of the flux divided by the factor. The flux therefore has a finite trace, and a nonzero trace would dominate a nonintegrable inverse-factor profile.

**Scope.** The state must have the supplied interior derivative. Passage to the full closed weak domain requires its integral flux representation.

Lean declaration `DufetelleMath.MathematicalFinance.tendsto_zero_cir_diffusion_flux_of_energy`
after `import DufetelleMath.MathematicalFinance.CIRStationaryCenteredEnergy`. [Lean source](../DufetelleMath/MathematicalFinance/CIRStationaryCenteredEnergy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Zero-trace evolution bound for the physical centered CIR graph

`dfm.finance.cir-centered-zero-trace-energy-bound` · Level B · Certified

**Hypotheses.** The gamma shape exceeds one. The spatial state is in the physical zero-marginal graph. A measurable uniformly bounded family of spatial forms satisfies a uniform Gårding inequality.

**Conclusion.** The square-integrable spatial state and its dual time derivative are controlled by the square-integrable dual source in the physical zero-trace graph.

**Formal proof.** Embed the centered graph in its dual through the actual density pivot. Use weighted backward averages in the primitive graph for the value estimate and the evolution equation for the derivative.

**Scope.** The estimate assumes the Gårding bound. Existence for arbitrary sources additionally requires surjectivity of the weak evolution operator.

Lean declaration `DufetelleMath.MathematicalFinance.cirCenteredEvolutionOperator_graph_le`
after `import DufetelleMath.MathematicalFinance.CIRCenteredTimeEnergy`. [Lean source](../DufetelleMath/MathematicalFinance/CIRCenteredTimeEnergy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)


## Finance

### All inverse moments from the affine Laplace law of integrated CIR variance

`dfm.finance.cir-integrated-variance-inverse-moments` · Level A · Certified

**Hypotheses.** The integrated factor is positive almost surely and its Laplace transform has the affine CIR form. The physical CIR parameters and the positive lower bound on maturity are given.

**Conclusion.** Every strictly negative moment is integrable with an explicit bound uniform over maturities separated from zero.

**Formal proof.** Verify the affine Riccati coefficient and the backward equation for the factor and its cumulative integral. Use the coefficient's square-root lower bound to obtain stretched exponential decay at large Laplace parameters. Integrate the Laplace envelope using the Gamma identity and Fubini.

**Scope.** The affine law follows from the tested expected Itô balance. The CIR law still needs to supply that balance.

Lean declaration `DufetelleMath.MathematicalFinance.cirIntegratedVariance_inverse_moment_of_laplace`
after `import DufetelleMath.MathematicalFinance.CIRIntegratedVarianceLaplace`. [Lean source](../DufetelleMath/MathematicalFinance/CIRIntegratedVarianceLaplace.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Almost-everywhere Volterra rate of the ordered log-square maturity price

`dfm.finance.log-square-maturity-volterra-rate` · Level A · Certified

**Hypotheses.** The diagonal contribution is interval integrable, and the two-time contribution is integrable on the product of the full maturity interval with itself.

**Conclusion.** The diagonal-plus-ordered-kernel price is absolutely continuous. Its maturity derivative equals the leverage multiplied by the sum of the factor mean and the earlier-time kernel integral.

**Formal proof.** Apply Fubini on the strict time triangle and remove the single endpoint of the inner integral by atomlessness. Rewrite the cumulative price as the integral of the rate. Apply the Lebesgue differentiation theorem.

**Scope.** The inputs are the two price kernels. Their stochastic identification requires the corresponding martingale isometry and chronological covariance.

Lean declaration `DufetelleMath.MathematicalFinance.ae_hasDerivAt_logSquareMaturity_eq_volterra`
after `import DufetelleMath.MathematicalFinance.OrderedSquarePriceKernels`. [Lean source](../DufetelleMath/MathematicalFinance/OrderedSquarePriceKernels.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analytic local inverse of the log-square Volterra market rate

`dfm.finance.log-square-volterra-analytic-inverse` · Level A · Certified

**Hypotheses.** The measurable market inputs satisfy the positive Volterra bands. The reference leverage class has a measurable representative in the positive invariant band.

**Conclusion.** There is a positive analytic local inverse in bounded market-rate coordinates. Its derivative has the exponential inverse-Jacobian bound in Theorem 22.2.

**Formal proof.** Compose bounded multiplication, chronological integral operators and the analytic positive square root. Normalize the differentiated equation by the positive rate factor. Invert the Volterra part by its factorial resolvent and apply the analytic inverse theorem.

**Scope.** The local inverse concerns the market-rate map for fixed deterministic factor kernels.

Lean declaration `DufetelleMath.MathematicalFinance.LogSquareVolterraData.exists_analytic_marketRateLp_localInverse`
after `import DufetelleMath.MathematicalFinance.LogSquareVolterraAnalytic`. [Lean source](../DufetelleMath/MathematicalFinance/LogSquareVolterraAnalytic.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Analyticity of a finite Markov path payoff under marked propagation

`dfm.finance.marked-path-price-analyticity` · Level A · Certified

**Hypotheses.** The adapted process has the stated Markov transition kernels. The initial density, mark multipliers and analytic forward operators pair with bounded measurable tests by the same initial law, marks and kernels.

**Conclusion.** The expectation of the product of finitely many bounded real marks is analytic in the parameter on the specified open region.

**Formal proof.** Use the conditional expectation pull-out property to integrate the last marked payoff against its transition kernel. Iterate on the smaller calendar and identify the result with the bounded linear forward compositions.

**Scope.** The Markov conditional expectations and the pairing of each forward operator with its transition kernel are hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.analyticOnNhd_markedPathExpectation`
after `import DufetelleMath.MathematicalFinance.MarkedKernelPropagation`. [Lean source](../DufetelleMath/MathematicalFinance/MarkedKernelPropagation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Backward L² adjoint for a calibrated payoff with an L²-bounded leverage derivative

`dfm.finance.volterra-payoff-l2-adjoint` · Level A · Certified

**Hypotheses.** The reference leverage has a measurable representative in the positive band. The payoff has a Fréchet derivative in bounded leverage coordinates, bounded also in the L² time norm.

**Conclusion.** The leverage derivative has an L² source. The backward Jacobian equation has an L² solution even for unbounded sources, and its integral pairing with the rate shock gives the locally calibrated derivative.

**Formal proof.** Extend the bounded derivative on embedded time classes using Hahn–Banach and take its Riesz representative. The normalized backward integral maps integrable fields into bounded fields. Solve the bounded correction using the earlier backward resolvent. Fubini transposes the differentiated market equation and the local inverse gives the derivative in rate coordinates.

**Scope.** The leverage derivative and its L² bound are supplied. The result does not require a bounded source.

Lean declaration `DufetelleMath.MathematicalFinance.LogSquareVolterraData.exists_calibrated_payoff_L2_adjoint_of_derivative_bound`
after `import DufetelleMath.MathematicalFinance.LogSquareVolterraL2Adjoint`. [Lean source](../DufetelleMath/MathematicalFinance/LogSquareVolterraL2Adjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Backward adjoint for a calibrated portfolio of marked squares

`dfm.finance.log-square-volterra-calibrated-adjoint` · Level A · Certified

**Hypotheses.** The reference leverage lies in the positive invariant band and has a measurable representative. The signed observation kernel is measurable and bounded on the triangle and diagonal.

**Conclusion.** The local calibrated marked price is analytic. Its strict derivative is the integral pairing against the backward adjoint with the exact diagonal and two ordered terms of its source.

**Formal proof.** Differentiate multiplication and the ordered price kernels in L-infinity and transpose the derivative by Fubini. Reflect the normalized Volterra operator in time to construct the backward resolvent. Pair the backward solution with the differentiated market equation to remove the leverage derivative.

**Scope.** The factor and price kernels are prescribed. The stochastic law is a separate input.

Lean declaration `DufetelleMath.MathematicalFinance.LogSquareVolterraData.exists_calibratedMarkedPrice_adjoint`
after `import DufetelleMath.MathematicalFinance.LogSquareVolterraAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/LogSquareVolterraAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Butterfly price extrema with several knots per cell and shared vertices

`dfm.finance.fragmented-butterfly-grid-extrema` · Level A · Certified

**Hypotheses.** An admissible law realizes the exact vanilla quotes. The given static portfolio replicates the reference spline. The residual is affine between finitely many interior knots, with prescribed point values and lateral limits and continuity at the quoted vertices.

**Conclusion.** The physical price infimum and supremum equal the spline price minus and plus the respective vertex-capacity program values, with shared resources at common vertices.

**Formal proof.** Select the physical point column at a knot and the adjacent lateral columns on each open fragment. Their interpolated rewards recover the residual and their charges are bounded by the quoted hats. Apply the butterfly realization theorem in both directions.

**Scope.** The static portfolio for the reference spline is supplied. Lateral extrema may be reached as limits of physical prices.

Lean declaration `DufetelleMath.MathematicalFinance.OneFixingMarket.FragmentedButterflyGrid.exact_price_extrema`
after `import DufetelleMath.MathematicalFinance.FragmentedButterflyGrid`. [Lean source](../DufetelleMath/MathematicalFinance/FragmentedButterflyGrid.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Certified calendar price envelope for squared log returns

`dfm.finance.realized-squared-return-calendar` · Level A · Certified

**Hypotheses.** Each fixing has a centered L² martingale increment and an integrable L²-valued variance process. The second moment and mean variance agree with the rational budget. The integrated instantaneous standard deviation obeys its budget.

**Conclusion.** The expected sum of squared log returns is in the verified rational interval.

**Formal proof.** Use the exact L² expansion, Cauchy–Schwarz and the Bochner triangle inequality to bound each squared return. Check rational upper bounds on square roots and sum the resulting inequalities.

**Scope.** The increment decomposition and the mean and dispersion inputs are hypotheses on the price law.

Lean declaration `DufetelleMath.MathematicalFinance.verifySquaredReturnCalendar_sum_variance_process`
after `import DufetelleMath.MathematicalFinance.RealizedSquaredReturnCalendar`. [Lean source](../DufetelleMath/MathematicalFinance/RealizedSquaredReturnCalendar.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Certified squared-return variance budget for the stationary gamma factor

`dfm.finance.gamma-factor-calendar-budget` · Level A · Certified

**Hypotheses.** The positive factor has the gamma law with shape 12 and rate 12 on a standard Borel probability space. Conditioning is on a sub-sigma-algebra.

**Conclusion.** The normalized conditional variance averaged over the price law is at most the rational factor budget used by the stationary gamma row of the verified calendar.

**Formal proof.** Integrate positive and negative powers against the gamma density. The centered fourth moment and inverse fourth moment yield the bound by conditional Jensen and Cauchy–Schwarz. Check its outward rational square root with the calendar verifier.

**Scope.** The stationary marginal law is a hypothesis. The result holds for any coupling with the price.

Lean declaration `DufetelleMath.MathematicalFinance.publishedGammaFactorVariance_le_calendar`
after `import DufetelleMath.MathematicalFinance.SquaredReturnMomentLaws`. [Lean source](../DufetelleMath/MathematicalFinance/SquaredReturnMomentLaws.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Chronological factor covariance of a two-driver marked Itô return

`dfm.finance.marked-ito-chronological-covariance` · Level A · Certified

**Hypotheses.** The return and the future factor value admit their specified finite-energy Itô representations with a random initial term measurable at time zero. The two drivers have martingale product.

**Conclusion.** The expected product of the marked return martingale and the weighted factor value is the negative of the integral of the signed covariance kernel up to the factor observation time.

**Formal proof.** Condition on the factor observation time and use zero initial value to cancel the initial term. Apply the bilinear Itô isometry to the same-driver leg and use the product martingale to cancel the orthogonal leg. Fubini gives the signed kernel.

**Scope.** The proposition uses a factor representation and integrands on a given probability space.

Lean declaration `DufetelleMath.MathematicalFinance.integral_markedIto_mul_factor_eq_kernel`
after `import DufetelleMath.MathematicalFinance.MarkedItoChronologicalCovariance`. [Lean source](../DufetelleMath/MathematicalFinance/MarkedItoChronologicalCovariance.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Existence and uniqueness for log-square maturity calibration

`dfm.finance.log-square-volterra-maturity-calibration` · Level A · Certified

**Hypotheses.** The prescribed maturity curve is absolutely continuous and starts at zero. Its derivative and the factor mean have positive bounded bands. Both measurable price kernels are nonnegative and essentially bounded on the chronological triangle.

**Conclusion.** A positive bounded measurable leverage reproduces the prescribed price at each maturity through the diagonal and ordered kernels. Any nonnegative measurable solution of the same maturity-rate equation equals it almost everywhere.

**Formal proof.** Use bounded representatives of the coefficients and solve the fixed-point equation by factorial Picard convergence. Recover the original kernels almost everywhere by Fubini. Integrate the calibrated rate and apply the fundamental theorem of calculus for the market curve.

**Scope.** The statement uses the prescribed two-time price kernels. It does not construct the stochastic factor law.

Lean declaration `DufetelleMath.MathematicalFinance.exists_logSquareVolterra_maturity_calibration`
after `import DufetelleMath.MathematicalFinance.LogSquareVolterraMaturity`. [Lean source](../DufetelleMath/MathematicalFinance/LogSquareVolterraMaturity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit Heston price kernels from the mild CIR factor

`dfm.finance.cir-mild-two-time-price-kernels` · Level A · Certified

**Hypotheses.** The nonnegative CIR factor starts at its long-run mean and has the displayed integrating-factor representation by a unit-clock finite-energy martingale.

**Conclusion.** The half-moment and crossed kernel have the stated Heston formulas at the two observation times.

**Formal proof.** Use the martingale mean and its bilinear chronological pairing, evaluate the finite-energy isometry with the physical square-root coefficient, and integrate the exponential weight exactly.

**Scope.** The mild stochastic representation is a hypothesis.

Lean declaration `DufetelleMath.MathematicalFinance.cir_mild_priceKernels`
after `import DufetelleMath.MathematicalFinance.CIRTimeMomentKernels`. [Lean source](../DufetelleMath/MathematicalFinance/CIRTimeMomentKernels.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit exp-OU half-moment and cross kernels

`dfm.finance.expou-two-time-price-kernels` · Level A · Certified

**Hypotheses.** The initial log-factor coordinate and the transition innovation have the given centered Gaussian product law, with the OU variances for either initial regime.

**Conclusion.** The factor has mean theta, its half-moment and crossed price kernel are the exponential formulas in the two-time Ornstein-Uhlenbeck calculation.

**Formal proof.** Evaluate the affine Gaussian exponential moments, then substitute the OU variance propagation identity and normalize each factor by its own log variance.

**Scope.** The Gaussian transition law and the crossed integrand are specified. The OU stochastic representation is separate.

Lean declaration `DufetelleMath.MathematicalFinance.expOU_priceKernels_at_times`
after `import DufetelleMath.MathematicalFinance.ExpOUMomentPriceKernels`. [Lean source](../DufetelleMath/MathematicalFinance/ExpOUMomentPriceKernels.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Explicit quadratic market remainder for a calibrated portfolio of marked squares

`dfm.finance.log-square-volterra-marked-price-remainder` · Level A · Certified

**Hypotheses.** Both leverage classes have measurable representatives in the positive invariant band. The signed observation kernel is measurable and bounded on the triangle and diagonal. The reference inverse Jacobian exists with the published exponential bound, as furnished by the analytic inverse theorem.

**Conclusion.** In observed maturity-rate coordinates the absolute error of the linearized marked-price increment is bounded by the squared rate shock times the explicit Theorem 22.2 constant.

**Formal proof.** Normalize the exact two-leverage secant and use the factorial resolvent to bound the leverage shock. Control the square-root remainder in the leverage band and integrate the weighted chronological kernels. Apply the portfolio derivative bound to the inverse linearization error.

**Scope.** The deterministic factor kernels and the weight are prescribed. The stochastic law is a separate input.

Lean declaration `DufetelleMath.MathematicalFinance.LogSquareVolterraData.abs_markedPriceLp_market_linear_remainder_le`
after `import DufetelleMath.MathematicalFinance.LogSquareVolterraPriceBounds`. [Lean source](../DufetelleMath/MathematicalFinance/LogSquareVolterraPriceBounds.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Factorial estimate for positive log-square Volterra calibration

`dfm.finance.log-square-volterra-picard-estimate` · Level A · Certified

**Hypotheses.** The mean and target rate are bounded above and strictly bounded away from zero. The nonnegative kernels are bounded on the time triangle. Both input leverages lie in the invariant band.

**Conclusion.** The difference of the two n-fold quotient iterates at time t is bounded by the initial uniform difference times the nth power of the rate constant times t, divided by n factorial.

**Formal proof.** Bound the square-root increment using the lower leverage bound. Subtract the quotient updates and integrate the previous bound only over the time prefix. Integrating the nth power gives the next factorial.

**Scope.** This is a sup-norm comparison of the iterates on the invariant leverage band.

Lean declaration `DufetelleMath.MathematicalFinance.LogSquareVolterraData.abs_iterate_bandUpdate_sub_le`
after `import DufetelleMath.MathematicalFinance.LogSquareVolterraPicard`. [Lean source](../DufetelleMath/MathematicalFinance/LogSquareVolterraPicard.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Fourth-moment bound for normalized conditional factor variance

`dfm.finance.normalized-conditional-factor-variance` · Level A · Certified

**Hypotheses.** A positive real factor with direct and inverse fourth moments is given on a standard Borel probability space, with conditioning on a sub-sigma-algebra.

**Conclusion.** The average conditional variance divided by the squared conditional mean is bounded by the square root of the product of the direct centered and inverse fourth moments.

**Formal proof.** Use the regular conditional probability to apply the centered second-moment inequality and the reciprocal-square Jensen inequality on almost every fibre. Apply Cauchy–Schwarz and conditional L² contraction to the two moment fields.

**Scope.** The factor is positive almost surely and the centering reference is deterministic.

Lean declaration `DufetelleMath.MathematicalFinance.integral_normalized_condVar_le_fourth_moments`
after `import DufetelleMath.MathematicalFinance.NormalizedConditionalFactorVariance`. [Lean source](../DufetelleMath/MathematicalFinance/NormalizedConditionalFactorVariance.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Global spot inversion on a positive local smile chart

`dfm.finance.compact-smile-spot-deformation` · Level A · Certified

**Hypotheses.** The finite family of payoff profiles is compactly supported with two continuous derivatives, and the time cutoffs are bounded in absolute value by one.

**Conclusion.** An explicit positive radius gives a globally invertible map of log-price at every time. The spatial derivative at its inverse takes values between one half and three halves.

**Formal proof.** Integrate the compact generator test using the derivative and payoff as a bounded primitive. Bound the derivative perturbation by the finite sum of the generator suprema. Strict monotonicity and bounded displacement give bijectivity.

**Scope.** The construction is deterministic. The law under the transformed Brownian dynamics and the market Jacobian need additional arguments.

Lean declaration `DufetelleMath.MathematicalFinance.smileSpotDeformation_compact_profiles`
after `import DufetelleMath.MathematicalFinance.LocalSmileDeformation`. [Lean source](../DufetelleMath/MathematicalFinance/LocalSmileDeformation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Integrated second variation for conditional Gaussian return densities

`dfm.finance.conditional-gaussian-path-score-bound` · Level A · Certified

**Hypotheses.** The conditional return coordinates have a product Gaussian law with given positive scales. The score coefficients and normalized second mean derivatives are fixed on the conditional slice.

**Conclusion.** The absolute second variation divided by the product density is integrable under the return law and bounded in aggregate by the sum of the coordinate budgets in (S) of Theorem 23.1.

**Formal proof.** Differentiate the Gaussian location-scale log density at fixed returns. Obtain standard normal moments through the fourth order from the moment-generating function. Use independence to sum the score variances and bound the absolute score slopes, then transfer along the affine location-scale map.

**Scope.** The statement applies to the conditional Gaussian slice. Stochastic coefficient bounds and differentiation of its outer expectation are separate.

Lean declaration `DufetelleMath.MathematicalFinance.conditionalGaussianJointDensity_secondVariation_returnLaw_bound`
after `import DufetelleMath.MathematicalFinance.ConditionalGaussianPathScores`. [Lean source](../DufetelleMath/MathematicalFinance/ConditionalGaussianPathScores.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Moment budgets for Gaussian location, scale and curvature scores

`dfm.finance.conditional-gaussian-moment-budgets` · Level A · Certified

**Hypotheses.** The conditional variance lies above its positive band lower bound times the accumulated factor. The weighted quotient integrals of the deterministic and Brownian terms satisfy the stated deterministic budgets.

**Conclusion.** The squares of the normalized location and scale coefficients and the absolute curvature are integrable, with the three explicit Theorem 23.1 constants.

**Formal proof.** Use the leverage lower bound in each denominator. Apply the quadratic inequality to the location split, then Cauchy-Schwarz to the curvature expectation. The associated even Itô moment estimate follows from Hölder and the regularized fractional-power differential inequality.

**Scope.** The quotient budgets and stopped expected Itô differential inequality are supplied.

Lean declaration `DufetelleMath.MathematicalFinance.stochastic_score_published_budgets`
after `import DufetelleMath.MathematicalFinance.ConditionalGaussianMomentBudgets`. [Lean source](../DufetelleMath/MathematicalFinance/ConditionalGaussianMomentBudgets.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Positive conditional variance projection onto the time and log-price law

`dfm.finance.log-price-time-conditional-variance` · Level A · Certified

**Hypotheses.** The log-price is measurable on the time-path product, the factor there is positive almost everywhere and integrable, and the deterministic leverage is positive and bounded.

**Conclusion.** There is a positive measurable conditional factor on time and log-price. Multiplying by the deterministic leverage supplies a local variance. The LSV normalized variance agrees along the original paths, and its weak pairing projects onto the same observed time-price law.

**Formal proof.** Prove almost-everywhere positivity of conditional expectation by testing its zero set. Factor the conditional expectation through the observed state and choose a positive version. Pull out the bounded state test and use the pushforward integration identity.

**Scope.** The time and path law are given. The assertion needs no density for the projected law.

Lean declaration `DufetelleMath.MathematicalFinance.exists_logPriceTime_conditionalVariance`
after `import DufetelleMath.MathematicalFinance.LogPriceTimeProjection`. [Lean source](../DufetelleMath/MathematicalFinance/LogPriceTimeProjection.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Quadratic Taylor remainder for bounded Borel payoffs of conditional Gaussian returns

`dfm.finance.conditional-gaussian-borel-payoff-taylor` · Level A · Certified

**Hypotheses.** The conditional return variances are positive and affine along the parameter segment. The mean jets have the stated derivatives. The weighted density and first variation are absolutely continuous along almost all segments, and the averaged score budget is finite and uniform.

**Conclusion.** The absolute integrated error of the linearized portfolio price is at most half the product of the payoff bound and the averaged second-variation budget.

**Formal proof.** Identify the joint Gaussian return density. Integrate the pointwise second variation in the fixed return coordinates and use the averaged score bound. Apply integration by parts on the parameter segment and Fubini to retain the factor one half.

**Scope.** The conditional Gaussian representation and the absolute continuity along the parameter segments are supplied. The statement permits discontinuous bounded Borel payoffs.

Lean declaration `DufetelleMath.MathematicalFinance.ConditionalGaussianSegment.abs_integral_payoff_taylor_remainder_le`
after `import DufetelleMath.MathematicalFinance.ConditionalGaussianSegment`. [Lean source](../DufetelleMath/MathematicalFinance/ConditionalGaussianSegment.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Rational squared-return price interval for a finite-energy Itô increment

`dfm.finance.finite-energy-squared-return-price-interval` · Level A · Certified

**Hypotheses.** The log increment is the difference of a finite-energy stochastic integral and half the variance drift. The instantaneous variance has an integrable L² representative and its mean and dispersion obey a verified daily rational budget.

**Conclusion.** The expected squared log increment lies between the verified rational price endpoints.

**Formal proof.** Obtain the interval Itô isometry by subtracting deterministic prefix isometries and using martingale orthogonality. Match the Bochner integral to the variance on each path by testing measurable sets before applying the squared-return envelope.

**Scope.** The log dynamics and the bounds on the variance process are hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.SquaredReturnDailyBudget.interval_of_finiteEnergy_logIncrement`
after `import DufetelleMath.MathematicalFinance.RealizedItoIncrement`. [Lean source](../DufetelleMath/MathematicalFinance/RealizedItoIncrement.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Replication of finite put splines on the whole price line

`dfm.finance.put-spline-replication` · Level A · Certified

**Hypotheses.** A real payoff is affine on every closed interval whose open interior has no knot from a given finite set.

**Conclusion.** One portfolio of cash, underlying and puts struck at those knots replicates the payoff on the whole real line.

**Formal proof.** Subtract the put position matching the slope jump at one knot. The remaining payoff is affine across that knot. Induct over the finite set.

**Scope.** The payoff uses affine tails and agrees with each affine segment at its endpoints.

Lean declaration `DufetelleMath.MathematicalFinance.exists_put_spline_replication`
after `import DufetelleMath.MathematicalFinance.PutSplineReplication`. [Lean source](../DufetelleMath/MathematicalFinance/PutSplineReplication.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Scalar forward equation for the prescribed lognormal mixture

`dfm.finance.prescribed-lognormal-mixture-forward-law` · Level A · Certified

**Hypotheses.** Both accumulated variances are positive and differentiable at the observation time. The two component log densities are normal with the minus-half-variance drift from the same starting price.

**Conclusion.** The time derivative of the mixture density equals half the sum of the first and second price derivatives of its local-variance flux.

**Formal proof.** Reflect the backward Gaussian variance identity to obtain its forward form. Use the mixture flux identity and linearity of differentiation.

**Scope.** The derivative is at times when the accumulated variances are differentiable. This is a scalar marginal statement.

Lean declaration `DufetelleMath.MathematicalFinance.prescribedLognormalMixture_hasDerivAt_forward`
after `import DufetelleMath.MathematicalFinance.PrescribedLognormalMixture`. [Lean source](../DufetelleMath/MathematicalFinance/PrescribedLognormalMixture.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Static vanilla replication of the expected squared logarithmic return

`dfm.finance.log-square-vanilla-replication` · Level A · Certified

**Hypotheses.** The spot is positive. Under the probability law the terminal asset is positive almost surely and its first moment and squared logarithmic return are integrable.

**Conclusion.** The expected squared logarithmic return equals the integral of put prices below spot and call prices above spot against the exact signed strike weight.

**Formal proof.** Use Taylor integration on the active interval of strikes. Integrable powers dominate the call weight at large strike. The nonnegative put strip is controlled by the pathwise square and the absolute call bound. Apply Fubini to both integrable product payoffs.

**Scope.** The formula uses undiscounted option values and a continuum of strikes.

Lean declaration `DufetelleMath.MathematicalFinance.integral_logSquared_eq_vanillaPriceStrip`
after `import DufetelleMath.MathematicalFinance.LogSquaredVanillaReplication`. [Lean source](../DufetelleMath/MathematicalFinance/LogSquaredVanillaReplication.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform first and second derivatives of the prescribed mixture local variance

`dfm.finance.prescribed-lognormal-mixture-spatial-regularity` · Level A · Certified

**Hypotheses.** The two accumulated variances are ordered and belong to a fixed compact strictly positive interval.

**Conclusion.** Explicit bounds control the first and second spatial derivatives of the local variance on the whole log-price line.

**Formal proof.** Write the local variance as an affine function of the logistic posterior weight. Bound the derivatives using exponential decay of the quadratic log-odds tail.

**Scope.** The derivative constants also depend on the difference of the two component variance levels.

Lean declaration `DufetelleMath.MathematicalFinance.prescribedLognormalMixtureVariance_uniform_deriv_bounds`
after `import DufetelleMath.MathematicalFinance.PrescribedMixtureRegularity`. [Lean source](../DufetelleMath/MathematicalFinance/PrescribedMixtureRegularity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform inverse moments of the time-averaged exp-OU factor

`dfm.finance.expou-averaged-factor-inverse-moments` · Level A · Certified

**Hypotheses.** The jointly measurable log-factor has centered Gaussian marginals with a uniform variance bound. The factor is normalized with a positive scale and the time interval has positive length.

**Conclusion.** Every inverse power of the time-averaged factor is integrable with the uniform lognormal bound.

**Formal proof.** Compute the exact real-order moments of each normalized lognormal marginal. Apply Hölder to obtain Jensen's inequality for inverse powers of a positive average. Average over the path law by Fubini.

**Scope.** The centered Gaussian marginals are given. The statement applies in both the point-start and stationary regimes.

Lean declaration `DufetelleMath.MathematicalFinance.expOU_interval_average_inverse_moment`
after `import DufetelleMath.MathematicalFinance.ExpOUFactorPowerMoments`. [Lean source](../DufetelleMath/MathematicalFinance/ExpOUFactorPowerMoments.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)


## Calibration

### Agreement of weak and higher terminal traces and source pairings

`dfm.calibration.periodic-terminal-trace-compatibility` · Level A · Certified

**Hypotheses.** The spatial periods are one. The higher equation and the weak equation intertwine via the graph and source coordinate maps, and the weak integral adjoint represents the terminal payoff.

**Conclusion.** The weak integral adjoint evaluated against a higher source equals the terminal payoff on the order-zero value of the higher graph's trace.

**Formal proof.** The pivot traces agree almost everywhere and have the same zero initial value. Their continuous representatives therefore agree. Apply the weak transposition to the graph embedding.

**Scope.** The source intertwining is supplied by the operator construction. The result uses the weak energy pairing.

Lean declaration `DufetelleMath.MathematicalFinance.periodicEnergyTerminalAdjoint_pairs_higher_source`
after `import DufetelleMath.MathematicalFinance.PeriodicTerminalTraceCompatibility`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicTerminalTraceCompatibility.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Bochner synthesis of differentiated torus coefficients

`dfm.calibration.torus-bochner-fourier-derivative-synthesis` · Level A · Certified

**Hypotheses.** The torus field is Bochner L². Its axial difference quotients satisfy a uniform squared norm bound near zero.

**Conclusion.** A Bochner L² field has exactly the differentiated Fourier coefficient paths and its squared norm obeys the same bound. The full collection of coefficient paths determines the field.

**Formal proof.** Embed each coefficient path in its isometric single-mode component, synthesize the orthogonal series, and apply the integrated mode budget.

**Scope.** This constructs the field in Fourier coordinates. Its identification with a derivative in the physical Sobolev graph is separate.

Lean declaration `DufetelleMath.MathematicalFinance.exists_unitTorusBochner_derivative_field_of_differenceBound`
after `import DufetelleMath.MathematicalFinance.PeriodicBochnerFourierSynthesis`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicBochnerFourierSynthesis.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Bounded continuous pivot trace of the periodic weak energy graph

`dfm.calibration.periodic-weak-energy-pivot-trace` · Level A · Certified

**Hypotheses.** The spatial periods are positive. A state is in the zero-initial-trace periodic weak energy graph.

**Conclusion.** The pivot L² representative is continuous in time, agrees almost everywhere with the graph value and is zero initially. Evaluation at the terminal time defines a bounded linear map.

**Formal proof.** Use the constant diffusion inverse and identify the original graph value and dual rate of the constructed solution. The continuous representative is unique and the closed graph theorem gives boundedness.

**Scope.** The trace is measured in the pivot L² norm of the spatial field.

Lean declaration `DufetelleMath.MathematicalFinance.exists_periodicEnergyGraph_bounded_trace`
after `import DufetelleMath.MathematicalFinance.PeriodicEnergyPivotTrace`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicEnergyPivotTrace.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Bounded periodic Bochner operator for the local-variance risk density

`dfm.calibration.periodic-bochner-variance-risk-density` · Level A · Certified

**Hypotheses.** The factor cell has unit length and the two physical multiplier fields are jointly continuous on the closed unit cylinder.

**Conclusion.** The risk density is a bounded linear map from the second Sobolev Bochner source to a price-only L2 class. It agrees with the physical fibre formula on smooth jets.

**Formal proof.** Express the formula as bounded multiplication of weak derivative coordinates followed by a contractive fibre integral. Lift the continuously varying spatial operators to the Bochner space.

**Scope.** The construction takes an order-two adjoint field as input. The additional derivative of the terminal adjoint is a separate estimate.

Lean declaration `DufetelleMath.MathematicalFinance.exists_periodicPhysicalBochnerVarianceRiskOperator`
after `import DufetelleMath.MathematicalFinance.PeriodicLocalVarianceRiskLp`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicLocalVarianceRiskLp.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Combined spectral and temporal error in the conforming periodic graph

`dfm.calibration.periodic-fourier-time-trial-error` · Level A · Certified

**Hypotheses.** The periods are one. The state belongs to the higher zero-trace graph, its first time derivative has a representative in the value Sobolev space, and its second time derivative lies in the source Bochner space.

**Conclusion.** A conforming Fourier and affine-time candidate satisfies the sum of the exact spectral error estimate and the first-order time mesh estimate.

**Formal proof.** Project the first time derivative and average it on every cell. Commutation with Sobolev restriction and the zero-trace primitive relation identify both graph coordinates. Apply the time estimates and the spatial spectral tail.

**Scope.** This is an estimate for a conforming candidate. The exact least-squares minimizer obeys the residual certificate in a separate theorem.

Lean declaration `DufetelleMath.MathematicalFinance.exists_periodicFourierTime_spatial_temporal_error`
after `import DufetelleMath.MathematicalFinance.PeriodicFourierTimeRate`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicFourierTimeRate.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Conforming density with independent periodic space and time refinements

`dfm.calibration.periodic-fourier-time-independent-density` · Level A · Certified

**Hypotheses.** The spatial periods are one. The target belongs to the zero-trace parabolic graph.

**Conclusion.** For any positive tolerance there are independent spatial and temporal thresholds such that every trial space beyond both thresholds contains an approximation within that tolerance.

**Formal proof.** Choose a fixed frequency box for half of the tolerance, use density in time within that box, then use inclusion for every larger frequency box.

**Scope.** The statement gives approximation in the state norm. A separate least-squares estimate transfers this convergence to minimizers.

Lean declaration `DufetelleMath.MathematicalFinance.exists_periodicConformingFourierTimeSpace_dist_lt`
after `import DufetelleMath.MathematicalFinance.PeriodicFourierTimeDensity`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicFourierTimeDensity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Conforming time approximation at a fixed periodic Fourier cutoff

`dfm.calibration.periodic-fourier-time-density-at-cutoff` · Level A · Certified

**Hypotheses.** The trajectory is in the periodic zero-trace parabolic graph and the spatial Fourier cutoff is fixed.

**Conclusion.** For each positive tolerance and every sufficiently fine uniform time mesh, a conforming trajectory lies within the tolerance of the spatially truncated trajectory.

**Formal proof.** Restricting the Sobolev order is an isomorphism between the finite trial spaces of the same modes. Lift the truncated derivative through this inverse and approximate its Bochner rate by step functions. The lifted graph map is continuous.

**Scope.** The error is measured against the spatially truncated trajectory. The separate box exhaustion result controls the spatial error.

Lean declaration `DufetelleMath.MathematicalFinance.eventually_exists_periodicConformingFourierTimeSpace_dist_lt_cutoff`
after `import DufetelleMath.MathematicalFinance.PeriodicFourierTimeDensity`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicFourierTimeDensity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Conjugation by physical translation on the weak periodic energy graph

`dfm.calibration.periodic-weak-energy-adjoint-translation` · Level A · Certified

**Hypotheses.** The graph has unit periods, zero initial trace and nonnegative time horizon. The original weak state operator is invertible.

**Conclusion.** The translated graph operator and terminal payoff produce the source adjoint obtained by pulling tests back through the physical translation of the primal energy jet.

**Formal proof.** The mass pairing is equivariant when the value and dual source are translated together. The Bochner primitive and terminal trace commute with the same transformation. Apply the exact transposition conjugation identity.

**Scope.** The conjugacy formula gives the shifted operator. Bounding its increment in terms of the shift remains a separate estimate for the physical coefficients.

Lean declaration `DufetelleMath.MathematicalFinance.periodicUnitEnergyTerminalAdjoint_translate`
after `import DufetelleMath.MathematicalFinance.PeriodicWeakEnergyTranslation`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicWeakEnergyTranslation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Conservation of the integral of the compensated price pivot

`dfm.calibration.compensated-price-transport-pivot` · Level A · Certified

**Hypotheses.** The price characteristic is monotone and onto, and its derivative satisfies pointwise conservation of density times Jacobian.

**Conclusion.** The two weighted integrals agree for every test function. Integrability is equivalent in both coordinates.

**Formal proof.** Apply the one-dimensional Bochner change-of-variables theorem on the whole real line and replace the transported density times Jacobian by the initial density.

**Scope.** The characteristic and its differentiability are inputs. Separate lemmas verify conservation and its Jacobian bounds from the characteristic equations.

Lean declaration `DufetelleMath.MathematicalFinance.compensatedPriceTransport_integral_eq`
after `import DufetelleMath.MathematicalFinance.CompensatedPriceTransport`. [Lean source](../DufetelleMath/MathematicalFinance/CompensatedPriceTransport.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Energy inequality from the tested compensated-product tangent balance

`dfm.calibration.compensated-product-tangent-energy` · Level A · Certified

**Hypotheses.** The tested energy balance holds with the stated coercivity, lower-order current bound and dual source estimate. The ellipticity floor is positive and the correlation bound is below one.

**Conclusion.** The inequality retains one quarter of the correlation margin in the dissipation and has the explicit source constant in equation (9).

**Formal proof.** Apply Young’s inequality to the product of the dual source norm with the square root of the dissipation, then use the tested balance.

**Scope.** The balance on a noncompact closed graph and the variational inverse require further arguments.

Lean declaration `DufetelleMath.MathematicalFinance.compensatedProduct_tangentEnergy_le`
after `import DufetelleMath.MathematicalFinance.CompensatedTangentCurrents`. [Lean source](../DufetelleMath/MathematicalFinance/CompensatedTangentCurrents.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact dual weak price defect for a pair of calibrated laws

`dfm.calibration.exact-weak-dual-price-defect` · Level A · Certified

**Hypotheses.** The two tested weak balances give the stated difference of horizontal fluxes. All linear and remainder pairings on the finitely many marked lines are integrable.

**Conclusion.** The price change minus the direct source pairing is the residual of the state-only linear pairing plus the sum of the diagonal and crossed flux defects.

**Formal proof.** Expand the calibrated quotient and its square root. Split the direct market variation from the linear part of the weak flux. Integrate the exact remainder identities over every line.

**Scope.** The common balance includes time, factor, trace and marking terms. The weak balance for a specific diffusion and the convergence of noncompact test cutoffs are inputs.

Lean declaration `DufetelleMath.MathematicalFinance.calibratedWeakPrice_defect_eq`
after `import DufetelleMath.MathematicalFinance.ExactDualFluxDefect`. [Lean source](../DufetelleMath/MathematicalFinance/ExactDualFluxDefect.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Exact marginals and tilted mass of a separated CIR density score

`dfm.calibration.cir-concentrating-product-marginals` · Level A · Certified

**Hypotheses.** The factor law is a probability and the reference price density integrates to one. The separated factor score and the price-density-weighted amplitude each have zero mean, with the indicated integrability.

**Conclusion.** The perturbed density has both original marginals and its tilted factor mass is exactly the original price density times one plus the amplitude times the tilted factor score.

**Formal proof.** Integrate the two separated terms in each coordinate and use the exact zero means. Multiplying by the reference normalized variance extracts the tilted score moment.

**Scope.** This is a law admissibility and fibre identity. The strong-norm concentration bounds for the whole generator require additional estimates.

Lean declaration `DufetelleMath.MathematicalFinance.cirConcentratingProduct_marginals_eq`
after `import DufetelleMath.MathematicalFinance.CIRConcentrationProfile`. [Lean source](../DufetelleMath/MathematicalFinance/CIRConcentrationProfile.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Failure of the exponential multiplier bound in Gaussian energy

`dfm.calibration.exponential-ou-energy-multiplier-obstruction` · Level A · Certified

**Hypotheses.** The Gaussian variance is positive and the exponential slope is nonzero. The Gaussian mean is arbitrary.

**Conclusion.** No constant bounds the exponential weighted square integral by the Gaussian square norm and gradient energy on every smooth compact test.

**Formal proof.** Translate a smooth compact bump of fixed width smaller than the absolute slope times the Gaussian variance. The maximum possible Gaussian decay across the strip is slower than the exponential weight grows. Reflection and translation handle the other slope sign and mean.

**Scope.** The estimate concerns the Gaussian energy of the factor tests. It does not settle differentiability of market-selected prices.

Lean declaration `DufetelleMath.MathematicalFinance.not_expOUGaussian_energyMultiplier_bound_mean`
after `import DufetelleMath.MathematicalFinance.ExponentialOUEnergyObstruction`. [Lean source](../DufetelleMath/MathematicalFinance/ExponentialOUEnergyObstruction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Fourier derivative budget from Bochner torus translations

`dfm.calibration.torus-bochner-fourier-difference-quotient` · Level A · Certified

**Hypotheses.** The complex field is Bochner L² on the unit torus and axial difference quotients have a uniform squared norm bound near zero.

**Conclusion.** The sum of the squares of the differentiated spatial Fourier amplitudes integrated over the Bochner measure is bounded by the same constant.

**Formal proof.** The torus translation is measure preserving and each Fourier coefficient acquires its character phase. Bessel's inequality controls every finite family of modes. Integration in time and the modal difference quotient limit preserve the bound.

**Scope.** The difference quotient bound is a hypothesis. Deriving it from the physical generator and identifying the higher Sobolev representative are separate steps.

Lean declaration `DufetelleMath.MathematicalFinance.unitTorusBochner_derivativeModes_of_differenceQuotient_bound`
after `import DufetelleMath.MathematicalFinance.PeriodicFourierTranslation`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicFourierTranslation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Fréchet price derivative from weak fibre displacement rates

`dfm.calibration.price-derivative-from-fibre-displacement-rates` · Level A · Certified

**Hypotheses.** The normalized fibre displacements have order α greater than one half. The relative market increment has order one and the adjoint price pairing gives the stated remainder budget.

**Conclusion.** The candidate continuous linear price sensitivity is the Fréchet derivative.

**Formal proof.** Apply Cauchy–Schwarz to the tested flux remainders, then bound the norm products by powers of orders 2α, 1+α and 2. Each has order strictly greater than one.

**Scope.** The selected-law rates, cancellation in the weak identity and convergence of the noncompact cutoffs are external inputs.

Lean declaration `DufetelleMath.MathematicalFinance.hasFDerivAt_of_fibreDisplacement_rates`
after `import DufetelleMath.MathematicalFinance.MarkedFibrePriceRemainder`. [Lean source](../DufetelleMath/MathematicalFinance/MarkedFibrePriceRemainder.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Integrated Hölder loss for the centered calibration defect

`dfm.calibration.centered-defect-holder-loss` · Level A · Certified

**Hypotheses.** The nonnegative fibre loss J−1 has a finite rth moment for r at least one, the centered weighted variance V is integrable, and the squared defect d is at most (J−1)V almost everywhere.

**Conclusion.** The squared L^(2r/(r+1)) seminorm of d is bounded by the L^r seminorm of J−1 times the integral of V.

**Formal proof.** Raise the pointwise inequality to r/(r+1), apply Hölder with exponents r+1 and (r+1)/r, and raise the resulting integral bound to (r+1)/r.

**Scope.** In a normalized fibre the coefficient J−1 is attained by the inverse-weight score. The result requires the stated moment budget on the marginal measure.

Lean declaration `DufetelleMath.MathematicalFinance.centered_defect_holder_loss`
after `import DufetelleMath.MathematicalFinance.CenteredMomentSharpness`. [Lean source](../DufetelleMath/MathematicalFinance/CenteredMomentSharpness.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Interior flux balance for the compensated product reference

`dfm.calibration.compensated-product-reference-flux-balance` · Level A · Certified

**Hypotheses.** The scalar price density obeys the price current equation and the vertical compensating primitive has derivative equal to the centered variance multiplier times the stationary density.

**Conclusion.** The sum of the diagonal price flux and the crossed flux equals the time derivative of the product density.

**Formal proof.** Differentiate the separated factors. The diagonal price term carries the multiplier m, and the crossed term carries 1 minus m, so their sum gives the full time derivative of the product.

**Scope.** This identity holds for the interior derivatives. A distributional equation at a natural boundary and a stochastic realization require further hypotheses.

Lean declaration `DufetelleMath.MathematicalFinance.compensatedProductReference_fluxBalance`
after `import DufetelleMath.MathematicalFinance.CIRProductCompensation`. [Lean source](../DufetelleMath/MathematicalFinance/CIRProductCompensation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Inverse-width lower bound for the concentrated physical diagonal pairing

`dfm.calibration.cir-concentrating-diagonal-pairing` · Level A · Certified

**Hypotheses.** The price density and market variance are continuous and strictly positive at the centre, the compact profile keeps the perturbed moment positive, and the centre test has positive Dirichlet energy.

**Conclusion.** For all sufficiently small widths the rescaled physical diagonal pairing has magnitude at least the centre coefficients times half the Dirichlet energy divided by the strip width, uniformly on the time plateau.

**Formal proof.** Use the exact price-coordinate rescaling and uniform convergence on the compact rescaled strip. At constant centre coefficients integrate the second derivative against its own profile by parts.

**Scope.** This is the diagonal physical pairing. Identification with the full generator in the transported energy graph is a further step.

Lean declaration `DufetelleMath.MathematicalFinance.eventually_cirConcentration_physicalDiagonal_ge`
after `import DufetelleMath.MathematicalFinance.CIRConcentrationCoefficientLimit`. [Lean source](../DufetelleMath/MathematicalFinance/CIRConcentrationCoefficientLimit.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Isometric spatial translation on periodic Sobolev jets

`dfm.calibration.periodic-sobolev-jet-translation` · Level A · Certified · Definition

**Hypotheses.** The spatial periods are positive and the derivative order is an integer.

**Conclusion.** Physical translation of each derivative coordinate is an isometric equivalence of the full Sobolev space. The inverse is the opposite shift, and restriction to a lower order commutes with the equivalence.

**Formal proof.** On smooth periodic fields, translating a mixed derivative equals taking that derivative of the translated field. The componentwise isometry preserves the closed Sobolev subspace by density.

**Scope.** The spatial translation of the full parabolic graph also requires the dual rate transformation.

Lean declaration `DufetelleMath.MathematicalFinance.periodicSobolevHnTranslateEquiv`
after `import DufetelleMath.MathematicalFinance.PeriodicSobolevTranslation`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicSobolevTranslation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### One-order Sobolev gain for the physical terminal adjoint

`dfm.calibration.periodic-physical-terminal-adjoint-h2` · Level A · Certified

**Hypotheses.** The unit-periodic physical path has jointly continuous second-order spatial jets of the primitive data, and its weak parabolic graph operator is invertible. The terminal payoff belongs to periodic H¹.

**Conclusion.** The weak Bochner H¹ adjoint is the exact first-order restriction of a Bochner H² field on the same time interval.

**Formal proof.** Translate the physical coefficients, the weak equation, and the terminal payoff. The coefficient and payoff increments bound the adjoint difference quotients on both axes. Assemble the differentiated Fourier modes in the closed periodic Sobolev graph.

**Scope.** The graph inverse and the compact physical coefficient path are required. The conclusion is periodic spatial regularity.

Lean declaration `DufetelleMath.MathematicalFinance.exists_tangentParabolicFamily_terminalAdjoint_H2`
after `import DufetelleMath.MathematicalFinance.PeriodicPhysicalAdjointRegularity`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicPhysicalAdjointRegularity.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Periodic Fourier and affine-time conforming least squares

`dfm.calibration.periodic-fourier-time-least-squares` · Level A · Certified

**Hypotheses.** The spatial periods are one and the time horizon is nonnegative. A bounded linear operator from the periodic zero-trace graph to its source is invertible with an upper bound on its inverse norm.

**Conclusion.** The exact Hilbert least-squares residual has a unique minimizer in the finite-dimensional Fourier and affine-time trial space. Its graph error is bounded by the Hilbert residual times the inverse bound, with the corresponding error estimate against every trial trajectory.

**Formal proof.** Integrate the piecewise constant Sobolev Fourier slopes and restrict them to the derivative coordinate. The range is finite-dimensional, and exact minimization uses the Hilbert source product.

**Scope.** The theorem is for exact products and any invertible operator. Approximation rates for the trial space are a separate estimate.

Lean declaration `DufetelleMath.MathematicalFinance.existsUnique_periodicFourierTime_leastSquares`
after `import DufetelleMath.MathematicalFinance.PeriodicConformingSpaceTime`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicConformingSpaceTime.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical spatial energy bound for the concentrated CIR score

`dfm.calibration.cir-concentrating-score-spatial-energy` · Level A · Certified

**Hypotheses.** The smooth price profile and its derivative have finite square integrals, the stated factor moments exist, and the density inverse and logarithmic price derivative are bounded on the support of the localized profiles.

**Conclusion.** The spatial energy in the physical reference density is integrable. The exact width powers multiplying its lower-order and horizontal derivative budgets are one and minus one.

**Formal proof.** Integrate the factor profile moments first, bound the squared horizontal derivative using Young’s inequality, and use the exact dilation formula on the real price line.

**Scope.** The bound uses the physical score and its explicit derivatives. The identification of the transported tangent graph and its full generator is separate.

Lean declaration `DufetelleMath.MathematicalFinance.cirConcentration_scoreSpatialEnergy_integral_le`
after `import DufetelleMath.MathematicalFinance.CIRConcentrationScoreEnergy`. [Lean source](../DufetelleMath/MathematicalFinance/CIRConcentrationScoreEnergy.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Physical variance source pairing on the weak and higher Bochner jets

`dfm.calibration.periodic-bochner-variance-source-pairing` · Level A · Certified

**Hypotheses.** The two bounded risk coefficients, the spatial source and the variance direction agree almost everywhere with the physical smooth-in-space representatives. The weak adjoint is the first-order restriction of the second-order Bochner field.

**Conclusion.** The original time-integrated energy pairing with the variance source equals the time-integrated price-coordinate pairing with the risk density of equation (7).

**Formal proof.** Extend the smooth integration by parts to all value jets in H² by continuity and density. Use Bochner multiplication and fibre integration to identify the two sides almost everywhere in time.

**Scope.** The physical variance direction is smooth in space on each represented time slice. Values are taken on the unit periodic rectangle.

Lean declaration `DufetelleMath.MathematicalFinance.periodicBochnerVarianceSource_pairing_H2`
after `import DufetelleMath.MathematicalFinance.PeriodicBochnerVarianceSourcePairing`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicBochnerVarianceSourcePairing.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Quantitative coefficient dependence of the weak periodic tangent generator

`dfm.calibration.periodic-weak-generator-coefficient-increment` · Level A · Certified

**Hypotheses.** The nine spatial coefficients of each current pair are bounded by C in supremum norm, and corresponding coefficients differ by at most epsilon.

**Conclusion.** The negative divergences of the two current pairs differ by at most 2(3+6C) times epsilon in the operator norm from periodic H¹ to its dual.

**Formal proof.** Use the contraction of multiplication in the coefficient supremum norm, the fibre projection and the three jet coordinates. Expand each two-coefficient difference and bound the negative divergence by 2 using the flux pairings.

**Scope.** The estimate concerns unit periods and the original maximum norms of the jets and currents.

Lean declaration `DufetelleMath.MathematicalFinance.norm_tangentSpatialOperatorFromCoefficients_sub_le`
after `import DufetelleMath.MathematicalFinance.TangentCoefficientOperators`. [Lean source](../DufetelleMath/MathematicalFinance/TangentCoefficientOperators.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Real periodic rectangle translation and its torus Fourier chart

`dfm.calibration.periodic-real-rectangle-translation` · Level A · Certified

**Hypotheses.** The rectangle has positive periods and normalized product measure.

**Conclusion.** Real L² translation is isometric and corresponds to the torus translation after complexification. It agrees almost everywhere with ordinary translation of a continuous periodic representative.

**Formal proof.** Normalize to the torus by a measure-preserving isomorphism. Translation and complexification commute by their pointwise formulas. The periodic representative descends continuously to the quotient.

**Scope.** The result concerns spatial L². Applying the same shift to a Sobolev jet requires compatibility with weak spatial derivatives.

Lean declaration `DufetelleMath.MathematicalFinance.periodicRectangleRealTranslate_fourier_chart`
after `import DufetelleMath.MathematicalFinance.PeriodicRectangleTorusTranslation`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicRectangleTorusTranslation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Spectral tail bound in the periodic parabolic graph norm

`dfm.calibration.periodic-fourier-graph-tail-bound` · Level A · Certified

**Hypotheses.** The periods are one and the state belongs to the zero-trace parabolic graph of integer order s+j.

**Conclusion.** The rectangular Fourier tail in the lower graph norm is bounded by the higher graph norm times (1+4 pi^2 N^2)^(-j/2) and the graph coordinate comparison factor sqrt(3^(s+j+3)).

**Formal proof.** Parseval identifies the Fourier remainder on each derivative coordinate. The high-order jets control the weighted mode budget. Apply the spatial estimates to both Bochner coordinates.

**Scope.** The bound concerns spatial truncation. A conforming time interpolation is a separate step.

Lean declaration `DufetelleMath.MathematicalFinance.norm_periodicHigherEnergyGraphFourierBox_restrict_sub_le`
after `import DufetelleMath.MathematicalFinance.PeriodicFourierGraphTail`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicFourierGraphTail.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Strong convergence of periodic Fourier truncations on the parabolic graph

`dfm.calibration.periodic-fourier-truncation-graph-convergence` · Level A · Certified

**Hypotheses.** The rectangle has positive periods. The trajectory is in the periodic zero-trace parabolic graph and the frequency boxes exhaust the rectangular Fourier basis.

**Conclusion.** Truncating the value and time derivative with the same Fourier box preserves the graph condition and converges in its original norm.

**Formal proof.** The spatial jets of the finite Fourier polynomials live in the selected finite-dimensional Sobolev trial space. Truncation commutes with Sobolev restriction and the time primitive, and contraction yields convergence of both Bochner coordinates.

**Scope.** The convergence theorem uses an exhausting sequence. The quantitative combined time and spatial approximation is a separate estimate.

Lean declaration `DufetelleMath.MathematicalFinance.tendsto_periodicHigherEnergyGraphFourierBox`
after `import DufetelleMath.MathematicalFinance.PeriodicFourierGraphTruncation`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicFourierGraphTruncation.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Total variation bounds for the weak flux defects in one factor fibre

`dfm.calibration.physical-marked-fibre-flux-bounds` · Level A · Certified

**Hypotheses.** Both laws have positive mass and positive tilted mass on the fibre. The signed marks are dominated by their total densities, and the weighted displacement is integrable.

**Conclusion.** The diagonal, crossed and CIR-weighted defects after subtraction of the fixed-surface linear variations have explicit quadratic bounds in the weighted mass displacements.

**Formal proof.** Control the mass ratios by the same weighted displacement, apply Cauchy–Schwarz to the crossed field, and use the exact flux cancellation identities before restoring the physical density units.

**Scope.** The estimate is on a single fibre. The market law, the rates of displacement across price and time and the adjoint pairings have to be established separately.

Lean declaration `DufetelleMath.MathematicalFinance.physicalMarkedFibreFlux_integral_bounds`
after `import DufetelleMath.MathematicalFinance.PhysicalMarkedFibreFlux`. [Lean source](../DufetelleMath/MathematicalFinance/PhysicalMarkedFibreFlux.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unbounded compensated correlation for an exponential OU factor

`dfm.calibration.exponential-ou-compensation-obstruction` · Level A · Certified

**Hypotheses.** The centered Gaussian factor law has positive variance, the exponential tilt is nonzero and the price transport current is nonzero.

**Conclusion.** The compensated factor flux multiplied by the price current cannot be bounded by a constant times the square root of the normalized variance factor.

**Formal proof.** Identify the tilted density as a translated Gaussian and use a tail strip of width one over the factor value for a lower bound. The exponential growth divided by the factor value diverges. Reflection handles negative tilt.

**Scope.** This concerns the compensated product reference. It does not assert an obstruction to every nonproduct calibration.

Lean declaration `DufetelleMath.MathematicalFinance.not_expOUCompensatingFactor_bounded`
after `import DufetelleMath.MathematicalFinance.ExponentialOUProductObstruction`. [Lean source](../DufetelleMath/MathematicalFinance/ExponentialOUProductObstruction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unbounded conditional moment product under a Gaussian price marginal

`dfm.calibration.gaussian-ou-trace-moment-obstruction` · Level A · Certified

**Hypotheses.** The price has the standard Gaussian law. The two conditional factor means have opposite slopes b and −b and a common variance. The variance profile is exp(beta y), with b and beta nonzero.

**Conclusion.** The direct and inverse conditional variance moments have an essentially unbounded product under the Gaussian price law.

**Formal proof.** Compute the conditional Gaussian Laplace transforms. The product is the square of a hyperbolic cosine times a fixed positive constant. A strict superlevel set is open, nonempty and has positive Gaussian measure.

**Scope.** This is a statement about an initial trace. The construction does not assert that a point-start diffusion attains it at a later time.

Lean declaration `DufetelleMath.MathematicalFinance.gaussianOUTrace_not_ae_bounded_moment_product`
after `import DufetelleMath.MathematicalFinance.GaussianOUTrace`. [Lean source](../DufetelleMath/MathematicalFinance/GaussianOUTrace.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Uniform price convergence with a fixed Dupire variance gap

`dfm.calibration.dupire-uniform-price-obstruction` · Level A · Certified

**Hypotheses.** The prices have the prescribed maturity and strike derivatives. The maturity derivative is positive, the strike slope and curvature have strict margins, and a bounded strike cutoff with bounded first and second derivatives equals one at the central strike with vanishing second derivative.

**Conclusion.** There are uniformly vanishing price perturbations preserving maturity growth, strike decrease and convexity on the domain, with the same strictly positive Dupire variance gap at the central strike for every frequency.

**Formal proof.** Multiply a centered cosine by the strike cutoff and the inverse square frequency. Differentiate twice, use uniform derivative budgets and evaluate the resulting curvature shift at the center.

**Scope.** The statement concerns the Dupire quotient on its price domain and leaves the design of complete price surface reconstructions to separate results.

Lean declaration `DufetelleMath.MathematicalFinance.exists_dupire_uniform_price_obstruction`
after `import DufetelleMath.MathematicalFinance.DupireUniformPriceObstruction`. [Lean source](../DufetelleMath/MathematicalFinance/DupireUniformPriceObstruction.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

### Unique periodic terminal adjoint in the weak Bochner energy space

`dfm.calibration.periodic-energy-bochner-terminal-adjoint` · Level A · Certified

**Hypotheses.** The spatial periods are positive and the periodic weak state operator is invertible. The observation is a bounded functional of the terminal pivot trace.

**Conclusion.** The terminal payoff has a unique integral representative in Bochner L² of the periodic first Sobolev jets. Its original norm is bounded by the terminal observation and inverse operator bounds times the factor sqrt(3).

**Formal proof.** The three original jet coordinates give a Hilbert chart with forward bound sqrt(3) and inverse bound one. Apply the integral Bochner representation to the weak graph's terminal pivot trace.

**Scope.** The result certifies the weak energy regularity H¹. An additional argument is needed for H² along the physical coefficient path.

Lean declaration `DufetelleMath.MathematicalFinance.existsUnique_periodicEnergyTerminalAdjoint`
after `import DufetelleMath.MathematicalFinance.PeriodicEnergyBochnerAdjoint`. [Lean source](../DufetelleMath/MathematicalFinance/PeriodicEnergyBochnerAdjoint.lean)

[Related Lean applications](../docs/RECALIBRATION_V13.md)

## Open questions

### Unrestricted nonlinear uniqueness on the whole state space

Equality of laws with possibly different conditional moments on noncompact domains is open here. The certified nonlinear comparisons use a prescribed periodic regular or entropy class.

### Optional-time restart for general stochastic integrals

The indexed restart principles concern deterministic times and the local clocks specified in their statements.
