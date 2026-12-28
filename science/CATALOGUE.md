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

## Analysis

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

### Mixed Sobolev closure for interval sections

`dfm.analysis.mixed-sobolev-closure` · Level B · Certified

**Hypotheses.** Take an ordered real interval and a sigma-finite parameter measure. Supply the measurable approximating sections, their derivative fields and the mixed bounds specified by the theorem, with almost-everywhere convergence on the same sequence.

**Conclusion.** The limit has absolutely continuous representatives on almost every section, a jointly measurable derivative, and the controlled mixed norm.

**Formal proof.** Build scalar primitive representatives, recover a measurable derivative by difference quotients, then use sectional lower semicontinuity and Fatou in the parameter.

**Scope.** This is one-dimensional in the differentiated variable. The energy and convergence hypotheses refer to the same sequence.

Lean declaration `DufetelleMath.Analysis.mixed_sobolev_primitive_closure`
after `import Foundations.Analysis.MixedSobolevPrimitiveClosure`. [Lean source](../Foundations/Analysis/MixedSobolevPrimitiveClosure.lean)


## Measure theory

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

### Relative entropy uniqueness for positive classical periodic solutions

`dfm.pde.periodic-classical-entropy-uniqueness` · Level A · Certified

**Hypotheses.** Use positive classical periodic calibrated solution records for the same smooth coefficient family and initial density, the spatial jets and ellipticity/correlation conditions in the signature.

**Conclusion.** The classical densities coincide throughout the closed periodic cylinder.

**Formal proof.** Project the forward equations to the common smooth scalar marginal, derive the conditional relative entropy identity, control the moment error with conditional Pinsker and apply Gronwall.

**Scope.** The theorem compares classical positive solutions. It does not include arbitrary rough density solutions.

Lean declaration `DufetelleMath.MathematicalFinance.classical_relative_entropy_uniqueness`
after `import LSV.Periodic.Entropy.ClassicalUniqueness`. [Lean source](../LSV/Periodic/Entropy/ClassicalUniqueness.lean)

[Related Lean applications](../AI/Domains/PDE.md)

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

### Fixed-moment uniqueness in law at a prescribed price curve

`dfm.calibration.fixed-moment-law-uniqueness` · Level A · Certified

**Hypotheses.** Two weak log-price/factor solutions live on possibly different bases. The first is calibrated, the second uses the same fixed M, and both share the joint initial law and the prescribed log-price marginal for almost every positive time. Use the specified-law realization assumptions.

**Conclusion.** The distributions of the entire continuous (log-price, factor) paths agree.

**Formal proof.** Extend marginal equality to every time by continuity, realize both laws on the same common Brownian inputs, and apply the fixed-moment pathwise comparison.

**Scope.** A common price curve alone gives no equality of two independently chosen conditional moments.

Lean declaration `LSV.OriginalLSVCoefficientValues.fixed_moment_weak_uniqueness_at_price_curve`
after `import LSV.StrongExistence.FixedMomentLawUniqueness`. [Lean source](../LSV/StrongExistence/FixedMomentLawUniqueness.lean)

[Related Lean applications](../AI/Domains/MathematicalFinance.md)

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

### Positive factors under a local Feller bound

`dfm.calibration.interval-positive` · Level A · Certified

**Hypotheses.** Assume Target and the positive profile with diffusion s times the square root of the factor. The uniform local Feller index is at least ν > max(1, γ + ω). The joint law integrates the price, all positive integer factor powers and inverse powers of orders 0 < p < ν − 1, with positive initial factor.

**Conclusion.** One weak solution stays positive simultaneously in time and has all calibration and Sobolev conclusions for 1 < r < 2ν/(ν + max(1, γ + ω)).

**Formal proof.** Combine a direct and an inverse power before estimating the generator. Normalize their countable sum in the initial law and a common envelope. The dissipative term controls every inverse power of order below ν.

**Scope.** No assumption of autonomy or global affine comparison is needed. The endpoint exponent and nonlinear uniqueness are outside this conclusion.

Lean declaration `LSV.Interval.Corollaries.positive_factor_calibrated_weak_existence`
after `import LSV.Corollaries.Positive`. [Lean source](../LSV/Corollaries/Positive.lean)

[Related Lean applications](../verification/CorollaryAxioms.lean)

### Real factors of class G0 from the open-interval theorem

`dfm.calibration.interval-real` · Level A · Certified

**Hypotheses.** Assume Target, the real profile with positive bounded factor diffusion, one-sided quadratic drift control and uniform sub-Gaussian growth. The joint initial law integrates the price and some positive Gaussian exponential of the factor squared.

**Conclusion.** One calibrated weak solution has all open-interval conclusions, with both spatial Sobolev estimates for every 1 < r < 2.

**Formal proof.** A Gaussian potential with exponentially decreasing exponent gives the required bounds for every finite power. Apply the open-interval theorem once.

**Scope.** The law is selected. This statement does not give nonlinear uniqueness or the endpoint r = 2.

Lean declaration `LSV.Interval.Corollaries.real_calibrated_weak_existence`
after `import LSV.Corollaries.Real`. [Lean source](../LSV/Corollaries/Real.lean)

[Related Lean applications](../verification/CorollaryAxioms.lean)

### Reciprocal conditional moment regularity

`dfm.calibration.reciprocal-moment-regularity` · Level A · Certified

**Hypotheses.** On a compact price interval strictly inside the weak derivative interval, use a sigma-finite time measure and the limiting centred conditional-fibre field. Require the distributional identity ∂ₓM=M(centred mean+price mean), centring, a strictly positive finite lower bound of the marginal density and fibre marginal mass ≤1. Require finite joint centred and price energies and an essentially uniform marginally weighted inverse moment budget of order β>1.

**Conclusion.** The reciprocal square root of M has the mixed Sobolev regularity at exponent p=2β/(1+β), with absolutely continuous sections and the common limiting moment.

**Formal proof.** Apply sectional centring and Hölder to control the reciprocal derivative. Pass to mixed sectional bounds using one selected limit with the same marginal lower bound, and reconstruct measurable absolutely continuous sections.

**Scope.** The positive-time application uses bounds on each compact slab separately. The statement gives no uniform bound through time zero.

Lean declaration `DufetelleMath.MathematicalFinance.reciprocal_conditional_moment_regularity`
after `import LSV.Calibration.ConditionalSobolev.Regularity`. [Lean source](../LSV/Calibration/ConditionalSobolev/Regularity.lean)

[Related Lean applications](../AI/Domains/MathematicalFinance.md)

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

### Adjacent-interval compensation of the conditional CIR mass

`dfm.calibration.cir-compensation` · Level B · Certified

**Hypotheses.** Positive shape, probability profile with finite mean, locally absolutely continuous square root relative to the speed power and finite vertical energy.

**Conclusion.** The squared mass error is bounded by twice the radius divided by the squared index times the vertical energy below twice the radius.

**Formal proof.** Construct the weighted primitive on two intervals, select endpoints using divergence of dy/y and apply Cauchy–Schwarz.

**Scope.** There is no assumed boundary value for the relative density.

Lean declaration `LSV.Calibration.CIR.Profile.compensation`
after `import LSV.Calibration.CIR.Compensation`. [Lean source](../LSV/Calibration/CIR/Compensation.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Affine CIR transform of the selected calibrated path law

`dfm.calibration.cir-factor-transition` · Level B · Certified

**Hypotheses.** A calibrated weak solution from a complete test core and a positive time in the horizon.

**Conclusion.** The second projection has the affine CIR transform with the given initial factor law. Its second moment is uniformly bounded in time if the initial second moment is finite.

**Formal proof.** Test the joint equation with spatially truncated exponentials. Differentiate the expected backward exponential along the diagonal using the continuous path law. Bound the second finite difference of the transform and apply Fatou.

**Scope.** The transform is identified separately at each date. The result does not assert uniqueness of the joint process.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.WeakSolution.factor_transition`
after `import LSV.Calibration.CIR.FactorTransform`. [Lean source](../LSV/Calibration/CIR/FactorTransform.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### An integral criterion for concentration of the CIR Young limit

`dfm.calibration.cir-young-criterion` · Level B · Certified

**Hypotheses.** A calibrated Young limit as in (38) with integrable initial factor.

**Conclusion.** The limit kernel is a point mass almost everywhere if and only if the product of the centered ordinary and biased coordinates converges weakly to zero for each smooth compact test against every integrable price occupation weight.

**Formal proof.** Approximate base weights in L¹. Regularize the biased quotient by adding a constant to the mean and estimate its error. Identify the limit of each cross term and test by the covariance. Use the countable rigidity theorem.

**Scope.** The equivalence does not prove that the price equation forces the centered products to vanish.

Lean declaration `LSV.Calibration.CIR.FirstMoment.Young.criterion`
after `import LSV.Calibration.CIR.YoungCriterion`. [Lean source](../LSV/Calibration/CIR/YoungCriterion.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Common lower-tail estimate in the dynamic criterion

`dfm.calibration.cir-dynamic-boundary` · Level B · Certified

**Hypotheses.** Quadratic construction with time exponent m at least the CIR index.

**Conclusion.** The squared boundary weight has weighted integral bounded by a common constant times r to the power min(1/2,ν/2).

**Formal proof.** Use the Laplace transform of the actual factor and compare ordinary and size-biased conditional masses to a larger lower tail.

**Scope.** The constant depends on the CIR parameters, horizon and time power.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.boundary_budget`
after `import LSV.Calibration.CIR.DynamicBoundary`. [Lean source](../LSV/Calibration/CIR/DynamicBoundary.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Compensated endpoint cost on a price strip

`dfm.calibration.cir-vertical-loss` · Level B · Certified

**Hypotheses.** The limiting conditional density has unweighted vertical root energy on every positive time strip.

**Conclusion.** On each compact price strip away from the initial date the qM-weighted squared error of the compensated inverse root mean is little-o of the cutoff radius.

**Formal proof.** Slice the weak derivative, identify the probability profile on almost every fibre and apply the localized score bound with dominated convergence.

**Scope.** This controls the endpoint cost in (8.1). The price slope requires horizontal energy.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.Energy.loss_limit`
after `import LSV.Calibration.CIR.VerticalLoss`. [Lean source](../LSV/Calibration/CIR/VerticalLoss.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Consecutive smooth conditional masses (10.4)

`dfm.calibration.cir-dynamic-compensation` · Level B · Certified

**Hypotheses.** A quadratic construction on the closed half-line with strictly positive CIR index.

**Conclusion.** For consecutive dyadic radii, the absolute mass difference is bounded both by a constant times the square root of r(1+I) times the conditional boundary mass under that root, and by a constant times the product of the larger-scale truncated mass and the boundary mass.

**Formal proof.** An explicit primitive cancels the leading power. Integrate the vertical flux by parts with vanishing endpoint errors, then use Cauchy–Schwarz and comparability.

**Scope.** The initial multiplier y/(1+y) uses boundary mass one. No uniform inverse moment is assumed.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.estimate_four`
after `import LSV.Calibration.CIR.DynamicProfiles`. [Lean source](../LSV/Calibration/CIR/DynamicProfiles.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Directional Hessian of the CIR log partition

`dfm.calibration.cir-partition-hessian` · Level B · Certified

**Hypotheses.** Finite ambient test family, positive temperature, either weight, arbitrary dual vector and direction.

**Conclusion.** The directional second derivative is the expected squared centered test divided inside the expectation by the temperature times the weight.

**Formal proof.** Differentiate both the unnormalized density and its normalizer. The two centered linear terms vanish upon integration.

**Scope.** The Hessian can vanish on redundant directions. Strict dual optimality uses the quadratic penalty.

Lean declaration `LSV.Calibration.CIR.Stage.psi_hessian`
after `import LSV.Calibration.CIR.Hessian`. [Lean source](../LSV/Calibration/CIR/Hessian.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Energy and potential cost of corrected CIR moments

`dfm.calibration.cir-energy` · Level B · Certified

**Hypotheses.** A finite family of ambient tests, a price law, positive penalty and temperature bounded above.

**Conclusion.** The optimized value equals the weighted entropy times temperature plus expected potential and quadratic penalty. It controls half the potential plus the entire penalty up to a rank-independent constant.

**Formal proof.** Integrate the log partition identity and dominate the negative part by an integrable gamma envelope.

**Scope.** Static bound at the optimizer. Time differentiation is separate.

Lean declaration `LSV.Calibration.CIR.Stage.optimized_energy`
after `import LSV.Calibration.CIR.Energy`. [Lean source](../LSV/Calibration/CIR/Energy.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Exact inverse moment threshold on the closed half-line

`dfm.calibration.cir-inverse-threshold` · Level B · Certified

**Hypotheses.** Positive CIR parameters. The nonnegative factor marginals solve the weak time-dependent generator equation. Positive date and nonnegative exponent p.

**Conclusion.** The negative moment of order p is finite exactly when p is strictly below the CIR index.

**Formal proof.** Backward exponential tests identify the transform. A two-sided Laplace estimate and Fubini with the Mellin kernel give both directions, including equality at the threshold.

**Scope.** This is a property of the marginal equation. It does not construct joint LSV paths.

Lean declaration `LSV.Calibration.CIR.FactorEquation.inverse_moment`
after `import LSV.Calibration.CIR.SmallBall`. [Lean source](../LSV/Calibration/CIR/SmallBall.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Fixed-law CIR comparison by approximation, Lemma 5

`dfm.calibration.cir-comparison` · Level B · Certified

**Hypotheses.** A calibrated weak solution of the construction and absolutely continuous coefficient approximants on each positive-time strip with finite error U and squared slope V, U(1+V) tending to zero.

**Conclusion.** Copies on the same input coincide, and one Borel solution map realizes this path law on every prescribed basis.

**Formal proof.** Price each endpoint error against qM. Bound the central error by integrating moving windows, apply stopped Ito with compactly supported curvature and then decode the diagonal coupling.

**Scope.** The criterion is specific to the fixed path law. It does not assert uniqueness among different calibrated laws.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.comparison`
after `import LSV.Calibration.CIR.Criterion`. [Lean source](../LSV/Calibration/CIR/Criterion.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Half-line integration by parts for CIR conditional densities

`dfm.calibration.cir-vertical-parts` · Level B · Certified

**Hypotheses.** A finite-rank reconstruction and a twice differentiable potential with polynomial bounds. A differentiable scalar test and its derivative grow polynomially in the admissible radius.

**Conclusion.** The average of (ν + yg)f + yf′ is zero, where g is the actual vertical derivative of the logarithmic density relative to the CIR speed power.

**Formal proof.** Obtain polynomial envelopes for the Gibbs density. Differentiate yu and take compact interval endpoints along sequences where the primitive tends to zero.

**Scope.** The growth radius allows inverse powers at zero only for the weighted scheme.

Lean declaration `LSV.Calibration.CIR.Stage.vertical_parts`
after `import LSV.Calibration.CIR.VerticalParts`. [Lean source](../LSV/Calibration/CIR/VerticalParts.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Integrated variation of the four calibration fluxes

`dfm.calibration.v5-flux-stability` · Level B · Certified

**Hypotheses.** V5 target and bounds with h < β < β*. Two conditional probability laws share the same base point. The Lyapunov costs are integrable and both variation norms are almost everywhere strongly measurable over the base.

**Conclusion.** The integrated sum of the four variation masses is bounded by a constant times the integrated cost to the power 1 − α and the integrated variation of the laws to the power α, where α = min(1 − 1/h, (1 − 1/(2h))(1 − 1/β)).

**Formal proof.** Take both Radon–Nikodym derivatives against the sum of the laws. Estimate powers of each normalized profile by the ratio bound. Order the two conditional moments, separate the covariance correction, and apply Hölder over the base.

**Scope.** The estimate compares disintegrated laws. Deriving the cost and disintegrations from an arbitrary weak solution is a separate step. The power is below one and the estimate alone gives no nonlinear uniqueness.

Lean declaration `LSV.Calibration.Comparison.v5_law_flux_stability`
after `import LSV.Calibration.Comparison.LawComparison`. [Lean source](../LSV/Calibration/Comparison/LawComparison.lean)

[Related Lean applications](../docs/FLUX_COMPARISON.md)

### Interior gradient estimate at every finite exponent

`dfm.calibration.interior-gradient` · Level B · Certified

**Hypotheses.** A spatially regularized one-dimensional divergence equation with time-measurable diffusion, uniform ellipticity, spatial Lipschitz control, bounded solution and bounded forcing in divergence form.

**Conclusion.** The integral of the p-th power of the spatial derivative on the interior cylinder is bounded by a constant times the p-th power of the joint height for every finite real p at least one.

**Formal proof.** Apply the quadratic BMO estimate and a dyadic excess argument with recentering on children of large quadratic cost.

**Scope.** This is a local unweighted estimate. Its use for a score requires compensation of small density values.

Lean declaration `LSV.Calibration.V5.Parabolic.interior_gradient`
after `import LSV.Calibration.V5.InteriorGradient`. [Lean source](../LSV/Calibration/V5/InteriorGradient.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Interior spatial Hölder control of the scalar price law

`dfm.calibration.cir-price-modulus` · Level B · Certified

**Hypotheses.** The scalar price equation has a uniformly elliptic coefficient, Borel in time and Lipschitz in space. Its continuous spatial density is bounded by B on a larger rectangle.

**Conclusion.** At relative distance e at most 1/8 the density changes by at most C B e^s for any fixed 1/2 ≤ s < 1.

**Formal proof.** Use the rectangle identity and interior gradient integrability for the regularized conservation equation. Iterate an oscillation estimate at the top time and pass to the price density.

**Scope.** The rectangle must stay at positive times. No time continuity of the spatial derivative is asserted.

Lean declaration `LSV.Calibration.CIR.Morrey.local_modulus`
after `import LSV.Calibration.CIR.MorreyPrice`. [Lean source](../LSV/Calibration/CIR/MorreyPrice.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Joint equation at every maturity for a limit of CIR regularizations

`dfm.calibration.cir-regular-balance` · Level B · Certified

**Hypotheses.** A joint narrow and strong limit of regularized constructions and a finite initial factor second moment.

**Conclusion.** The limiting joint laws obey the integrated generator equation of the original target for every smooth compact test at every maturity.

**Formal proof.** Quadratic confinement controls the first moment. Calibrated quotient convergence and the square-root product estimate yield convergence of all four fluxes.

**Scope.** The equation describes the selected joint curve. No uniqueness of nonlinear calibration is asserted.

Lean declaration `LSV.Calibration.CIR.Regularization.Family.Narrow.Joint.equation`
after `import LSV.Calibration.CIR.FamilyBalance`. [Lean source](../LSV/Calibration/CIR/FamilyBalance.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Joint extraction of conditional laws and their means with a single initial CIR moment

`dfm.calibration.cir-young-limit` · Level B · Certified

**Hypotheses.** Exact calibrations for the truncated initial states with the common reference price. The original factor is nonnegative with integrable first moment.

**Conclusion.** One subsequence converges jointly at every date and its graphs of conditional laws and means converge to a disintegrated measure over the same price occupation measure, as in (38).

**Formal proof.** Use a closed space of pairs with all truncated absolute moments bounded by the recorded mean. Its mean sublevels are compact. Apply (39), Prokhorov and disintegration, restoring the factor T after normalization.

**Scope.** This extraction alone does not identify a conditional law for the nonlinear limit. Covariance and the first moment identification require separate arguments.

Lean declaration `LSV.Calibration.CIR.FirstMoment.young_limit`
after `import LSV.Calibration.CIR.YoungLimit`. [Lean source](../LSV/Calibration/CIR/YoungLimit.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Joint plane law and price calibration for smooth targets

`dfm.calibration.plane-smooth` · Level B · Certified

**Hypotheses.** V5 inputs with the additional bounded derivative condition SecondDerivative on the price target.

**Conclusion.** Existence of the scalar price law and a calibrated solution on the plane with that price projection at every date and constant exponential price moment.

**Formal proof.** Construct the scalar realization and the integrated score input, then apply the calibrated plane equation theorem.

**Scope.** This does not cover price targets with corners. No uniform gap or quadratic moment of the factor is imposed.

Lean declaration `LSV.Calibration.V5.equation_exists_smooth`
after `import LSV.Calibration.V5.Physical`. [Lean source](../LSV/Calibration/V5/Physical.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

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

### Local coercivity of the tilted tail difference with correlation

`dfm.calibration.local-tail-coercivity` · Level B · Certified

**Hypotheses.** Two probability laws on the real line. The extended profile has a positive lower bound b and an integral representation with slope bounded by L on [l,u]. The correlation bound r satisfies L(u − l)/b < 1 − r². The mixed test is square integrable.

**Conclusion.** The tilted tail comparison with its principal mixed term retains a strictly positive fraction of the two quadratic energies.

**Formal proof.** Use Fubini to express the difference of the tilted tails as a principal term and a correction. Apply weighted Cauchy–Schwarz and bound the loss by the interval width.

**Scope.** This is a fixed-section inequality. The evolution inequality, the boundary terms and the initial trace of a stochastic solution require separate arguments.

Lean declaration `LSV.Calibration.Comparison.calibratedTailDifference_mixed_Icc`
after `import LSV.Calibration.Comparison.TailIdentity`. [Lean source](../LSV/Calibration/Comparison/TailIdentity.lean)

[Related Lean applications](../docs/FLUX_COMPARISON.md)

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

### Local price translations of conditional CIR densities without a second moment

`dfm.calibration.cir-price-translation` · Level B · Certified

**Hypotheses.** A weighted or plain sequence, positive initial strip date and bounded price window.

**Conclusion.** The integrated L¹ distance of conditional densities at x and x+d tends to zero as d decreases to zero, uniformly in rank.

**Formal proof.** Order the two means, estimate positive differences through size-biased roots, then truncate large means. The square of the root increment has an integrated bound quadratic in d.

**Scope.** This is a local conditional estimate. The full density also includes the scalar price law.

Lean declaration `LSV.Calibration.CIR.Sequence.price_shift_small`
after `import LSV.Calibration.CIR.StripTranslation`. [Lean source](../LSV/Calibration/CIR/StripTranslation.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Mean instantaneous variance of the calibrated asset

`dfm.calibration.expected-instantaneous-variance` · Level B · Certified

**Hypotheses.** Any calibrated V5 solution.

**Conclusion.** At almost every date the expected calibrated variance is the integral of the target local variance against the prescribed log-price law.

**Formal proof.** Pull the variance ratio out of the conditional expectation given log price and use the exact marginal law.

**Scope.** This statement is in time almost everywhere. It imposes no identity with the unleveraged forward curve.

Lean declaration `LSV.Calibration.V5.Solution.expected_variance`
after `import LSV.Calibration.V5.MeanVariance`. [Lean source](../LSV/Calibration/V5/MeanVariance.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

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

### One-factor Bergomi calibration for a positive Borel forward curve

`dfm.calibration.bergomi` · Level B · Certified

**Hypotheses.** (H), positive mean reversion and volatility of volatility, constant correlation of modulus below one, any finite positive Borel curve, zero initial factor and finite initial price expectation.

**Conclusion.** Weak and strong calibration for every exponential Lyapunov order above twice the volatility of volatility.

**Formal proof.** Compute the geometric scale, cancel the forward curve pointwise, then control both tails by a sum of exponentials.

**Scope.** Exponential kernel in one Markov factor only. The unleveraged model needs an integrable input curve.

Lean declaration `LSV.Calibration.V5.Bergomi.existence`
after `import LSV.Calibration.V5.BergomiTheorem`. [Lean source](../LSV/Calibration/V5/BergomiTheorem.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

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

### Positive mean-reverting factor with multiplicative volatility

`dfm.calibration.multiplicative-factor` · Level B · Certified

**Hypotheses.** Assume Target, positive constant mean reversion, level and volatility, V = y, factor diffusion σy and Borel correlation ρ(t,x) uniformly separated from ±1. The initial factor is positive, the price integrable and both moments of orders m and −m finite for some m > 2.

**Conclusion.** One calibrated weak law has the density and log conditional moment estimates for 1 < r < 2m/(m+2). The same law has a strong realization when correlation depends only on time.

**Formal proof.** Use the potential 1 + y^m + y^(−m) and verify the directional bounds. Lipschitz comparison proves pathwise uniqueness for the factor driven by both noises.

**Scope.** The strong conclusion requires price-independent correlation in this example. The critical exponent is excluded.

Lean declaration `LSV.Interval.Multiplicative.calibrated_existence`
after `import LSV.Autonomous.Application`. [Lean source](../LSV/Autonomous/Application.lean)

[Related Lean applications](../docs/EXISTENCE_FORTE.md)

### Prescribed original Brownian drivers in the Jacobi model

`dfm.calibration.jacobi-original` · Level B · Certified

**Hypotheses.** The Jacobi assumptions and the same two initial inverse moment bounds as in the price-driven theorem.

**Conclusion.** Two strong solution maps realize the same calibrated law, one for each convention. The original factor noise alone drives the variance, and both prices are true martingales.

**Formal proof.** Recover the independent pair on the selected law, compare the scalar factor with zero auxiliary correlation, then transfer both log and cash equations by a causal decoder.

**Scope.** The two maps act on their respective Brownian inputs. Uniqueness concerns a fixed marginal mean.

Lean declaration `LSV.Calibration.V5.Jacobi.Orders.both_drivers`
after `import LSV.Calibration.V5.JacobiDrivers`. [Lean source](../LSV/Calibration/V5/JacobiDrivers.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Preservation of conditional first moments in the CIR Young limit

`dfm.calibration.cir-young-admissible` · Level B · Certified

**Hypotheses.** A Young limit of the truncated calibrated solutions with integrable initial factor.

**Conclusion.** Almost every limit state has a strictly positive factor almost surely, a finite first moment and the recorded mean equal to that moment. The barycentre is the joint occupation law and its conditional first moment is integrable.

**Formal proof.** Test against products and integrate narrow convergence over time. Clip the deficit of each truncated moment at one. Estimate its integral by the unconditional tail in (37) and pass to the limit twice.

**Scope.** The subsequent concentration theorem rules out oscillations between admissible states.

Lean declaration `LSV.Calibration.CIR.FirstMoment.Young.admissible`
after `import LSV.Calibration.CIR.YoungAdmissible`. [Lean source](../LSV/Calibration/CIR/YoungAdmissible.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Price derivative of log mass ratios (10.3)

`dfm.calibration.cir-dynamic-gradient` · Level B · Certified

**Hypotheses.** Selected quadratic construction, positive CIR index and an arbitrary dyadic scale. Integrability of the regular cost in (10.2) is used for the section derivative identity.

**Conclusion.** The derivative of the logarithmic ratio is bounded by an index-dependent constant times the square root of X divided by the product of the radius and the biased mass.

**Formal proof.** Apply the bounded multiplier projection twice. An integrating factor gives the weak logarithmic chain rule from local integrability of the quotient.

**Scope.** The estimates hold almost everywhere. The Borel versions may differ from their absolutely continuous representatives.

Lean declaration `LSV.Calibration.CIR.Quadratic.Construction.estimate_three`
after `import LSV.Calibration.CIR.DynamicGradient`. [Lean source](../LSV/Calibration/CIR/DynamicGradient.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Restoration of the physical variance on a realized curve

`dfm.calibration.physical-conditional` · Level B · Certified

**Hypotheses.** An Equation solution, the scale integrability condition (9) and a measurable family of observations with the prescribed laws almost everywhere in time.

**Conclusion.** The physical variance and restored denominator are integrable at almost every date. The denominator equals the conditional expectation given the price coordinate.

**Formal proof.** Use the cylinder moment of order h, disintegrate in time and apply Hölder and conditional expectation under the observed law.

**Scope.** The result applies to any realization and does not construct its driving noises.

Lean declaration `LSV.Calibration.V5.Equation.physical_conditional`
after `import LSV.Calibration.V5.Physical`. [Lean source](../LSV/Calibration/V5/Physical.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

### Rigidity of the conditional law and its mean from polarised covariance

`dfm.calibration.cir-covariance-rigidity` · Level B · Certified

**Hypotheses.** A probability on pairs (K,m) with K supported on the positive half-line, m its finite first moment, and an integrable barycentre. The diagonal tests of the mixed biased and ordinary draws agree with those of the product of their marginals for the specified smooth probes and their sums.

**Conclusion.** The probability is the point mass at its barycentre law and that law’s first moment.

**Formal proof.** Polarise and recover the measures on rational rectangles. Compare the two orientations using a bounded Radon–Nikodym derivative, prove independence and then zero variance under the mean-weighted law. Invert the size bias.

**Scope.** This is a pointwise consequence of the covariance identities. Applying it to a subsequential limit also requires proving those identities. A mass at zero is excluded.

Lean declaration `LSV.Calibration.CIR.Rigidity.point_mass`
after `import LSV.Calibration.CIR.RigidityState`. [Lean source](../LSV/Calibration/CIR/RigidityState.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Smooth superlinear CIR potential from a first moment

`dfm.calibration.cir-plain-potential` · Level B · Certified

**Hypotheses.** A probability measure on the closed half-plane with integrable second coordinate.

**Conclusion.** There is a smooth superlinear potential with expectation at most two plus the initial first moment, logarithmic slope bound, bounded rescaled curvature and bounded-above CIR generator for every positive parameter triple.

**Formal proof.** Choose separated cutoffs by dominated convergence. Integrate a locally finite sum of smooth transitions and use disjointness of their derivative supports.

**Scope.** The construction depends on the initial law and has no uniform polynomial growth from below of degree greater than one.

Lean declaration `LSV.Calibration.CIR.plain_potential`
after `import LSV.Calibration.CIR.Plain`. [Lean source](../LSV/Calibration/CIR/Plain.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Subcritical joint density regularity with a variable correlation gap

`dfm.calibration.sobolev-v5` · Level B · Certified

**Hypotheses.** A sequence of corrected V5 moment solutions, a strong density limit satisfying the plane equation, positive lower time and an allowed exponent r.

**Conclusion.** The zero extension and its r-th root satisfy both space-time Sobolev estimates in (14).

**Formal proof.** Bound the root derivatives on each strip, use strong convergence of densities, and close the weak derivative identities.

**Scope.** The critical endpoint is excluded.

Lean declaration `LSV.Calibration.V5.Sequence.plane_sobolev`
after `import LSV.Calibration.V5.Sobolev`. [Lean source](../LSV/Calibration/V5/Sobolev.lean)

[Related Lean applications](../docs/CALIBRATION_V5.md)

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

### Time evolution of the finite-rank CIR calibration energy

`dfm.calibration.cir-energy-identity` · Level B · Certified

**Hypotheses.** A solution of the corrected moments equation with a scalar price coupling satisfying the price equation. The potential is twice differentiable on the open ray and its CIR drift has an integrable power bound.

**Conclusion.** On every closed positive time strip the optimal value is absolutely continuous. Its derivative is the temperature rate times entropy, plus temperature times the expected joint generator of the entropy test, plus expected potential drift.

**Formal proof.** Extend the price equation to compact C² tests by convolution. Compare the optimizing values at both endpoints of each time cell. Cancel the conditional size bias and separate the generator terms using the explicit derivatives of the partition.

**Scope.** This is the identity at finite rank. Uniform estimates require control of its signed terms.

Lean declaration `LSV.Calibration.CIR.Scheme.energy_identity`
after `import LSV.Calibration.CIR.EnergyIdentity`. [Lean source](../LSV/Calibration/CIR/EnergyIdentity.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Transfer from fixed-law uniqueness to a strong CIR calibration map

`dfm.calibration.cir-realization` · Level B · Certified

**Hypotheses.** A calibrated weak solution from the construction and uniqueness of coupled copies of its fixed path law in the chosen convention.

**Conclusion.** One Borel map of the initial pair and both Brownian paths realizes the same law on every prescribed basis after relative completion.

**Formal proof.** Rotate, transfer the three two-driver equations, duplicate conditionally on the input and decode the diagonal conditional law.

**Scope.** Uniqueness for the price coordinate is a hypothesis at this step.

Lean declaration `LSV.Calibration.CIR.Sequence.Limit.WeakSolution.realization`
after `import LSV.Calibration.CIR.Realization`. [Lean source](../LSV/Calibration/CIR/Realization.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Uniform integrability of the approximating factor marginals

`dfm.calibration.cir-first-tail` · Level B · Certified

**Hypotheses.** A sequence of corrected moment solutions with a superlinear potential and the uniform budget of either regime.

**Conclusion.** Above a sufficiently high threshold the first moment tail is arbitrarily small at every date and rank, as in (7.1).

**Formal proof.** Use the ratio U(y)/y at infinity and compare the potential expectation to the larger of the initial and finite-rank bounds.

**Scope.** A uniform bound on the first moment alone would be insufficient.

Lean declaration `LSV.Calibration.CIR.Sequence.first_tail`
after `import LSV.Calibration.CIR.Tail`. [Lean source](../LSV/Calibration/CIR/Tail.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Uniform price-flux costs for zero-mean tests

`dfm.calibration.cir-flux-bands` · Level B · Certified

**Hypotheses.** A uniformly elliptic Lipschitz coefficient has a spatial derivative uniformly s-Hölder, 1/2 < s < 1. The test is smooth, compactly supported, of mean zero and has bounded absolute mass and first absolute derivative moment.

**Conclusion.** For every p > 1, each tested half-flux divided by the relative scale to power s has weighted p-cost at most J τ^(1-p/2) on (τ,2τ]. The constants are common to all initial price laws.

**Formal proof.** Cancel Taylor terms, apply the interior divergence estimate on nested rectangles, use Gaussian comparison and integrate over starting points by weighted Hölder.

**Scope.** This estimate applies to centered test kernels. The theorem uses a coefficient representative at every date. Morrey.representative obtains one under the almost-everywhere hypothesis.

Lean declaration `LSV.Calibration.CIR.Morrey.bands`
after `import LSV.Calibration.CIR.TaylorBands`. [Lean source](../LSV/Calibration/CIR/TaylorBands.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

### Uniform starting inequality for the dynamic CIR criterion

`dfm.calibration.cir-initial-inequality` · Level B · Certified

**Hypotheses.** Spatially Lipschitz correlation, finite exponential price and second factor moments, nonnegative factor, integer power at least two. The targets have common ellipticity and price Lipschitz constants and individually bounded weak second price derivatives.

**Conclusion.** There are two common positive constants. For every such target one obtains a calibrated weak solution and limiting gradients with N bounded by the first constant plus the second times the signed score pairing.

**Formal proof.** Use quadratic confinement, the scalar score bands, the weak limit of the logarithms and the CIR second moment from the Laplace transform.

**Scope.** This is (10.1). Bounding the remaining signed pairing uniformly needs the dynamic argument.

Lean declaration `LSV.Calibration.CIR.Quadratic.uniform`
after `import LSV.Calibration.CIR.QuadraticConstruction`. [Lean source](../LSV/Calibration/CIR/QuadraticConstruction.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Uniqueness for calibrated solutions with the same conditional mean

`dfm.calibration.cir-prescribed-mean` · Level B · Certified

**Hypotheses.** A calibrated reference law with unweighted root dissipation on each positive time strip, Lipschitz spatial correlation with a uniform gap, and a fixed driver convention. Competitors have the same initial law, scalar price law and conditional mean almost everywhere for the price occupation measure.

**Conclusion.** Pathwise comparison on a common completed basis, uniqueness of the joint law of inputs and paths, and strong realization.

**Formal proof.** The deterministic error costs depend on the joint law only through q and qM. Pull the same estimates back under both laws, compare factors and prices, then recover every solution by the reference solution map.

**Scope.** The competing law needs no dissipation estimate. Nonlinear uniqueness across different mean fields remains open.

Lean declaration `LSV.Calibration.CIR.Reference.Curve.proposition_four`
after `import LSV.Calibration.CIR.PrescribedMean`. [Lean source](../LSV/Calibration/CIR/PrescribedMean.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

### Variation of the calibrated price variance for two conditional laws

`dfm.calibration.v5-price-stability` · Level B · Certified

**Hypotheses.** V5 target and bounds with h < β < β*. The pair of probability laws has integrable Lyapunov costs. The variations of the laws and price fluxes are almost everywhere strongly measurable over the common base.

**Conclusion.** For the price variance component the integrated variation estimate holds with exponent 1 − 1/β, including the target variance.

**Formal proof.** Compare the two normalized probability densities in the order of their moments. Transfer the estimate to signed measures and integrate against the common base measure.

**Scope.** The larger exponent concerns only the price variance. Neither equality of the two conditional moments nor equality of the laws is assumed or deduced.

Lean declaration `LSV.Calibration.Comparison.v5_law_price_stability`
after `import LSV.Calibration.Comparison.LawComparison`. [Lean source](../LSV/Calibration/Comparison/LawComparison.lean)

[Related Lean applications](../docs/FLUX_COMPARISON.md)

### Variational characterization of the two conditional CIR entropies

`dfm.calibration.cir-gibbs` · Level B · Certified

**Hypotheses.** A conditional slice under either weight. Competitors have unit mass, are nonnegative and have integrable net reward.

**Conclusion.** The normalized probability attains the log partition and is the unique maximizer up to null sets.

**Formal proof.** Integrate the relative entropy gap with a zero-mass correction. Recover the multiplier from the unit mass of the original density.

**Scope.** Uniqueness concerns the conditional optimization for a fixed dual field.

Lean declaration `LSV.Calibration.CIR.Slice.optimality`
after `import LSV.Calibration.CIR.Optimality`. [Lean source](../LSV/Calibration/CIR/Optimality.lean)

[Related Lean applications](../docs/CALIBRATION_CIR.md)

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

## Open questions

### Unrestricted nonlinear uniqueness on the whole state space

Equality of laws with possibly different conditional moments on noncompact domains is open here. The certified nonlinear comparisons use a prescribed periodic regular or entropy class.

### Optional-time restart for general stochastic integrals

The indexed restart principles concern deterministic times and the local clocks specified in their statements.
