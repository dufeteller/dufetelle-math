# Changelog

## 2.4.0 — 2026-12-27

- Extend exact LSV calibration to the general V5 and CIR settings.
  See the [guide to the four texts](docs/RESULTATS_CALIBRATION.md).
- Add attribution headers to first-party Lean sources, DOI lookup for
  named results, and [BibTeX references](science/DufetelleMath.bib).

- Complete CIR Lemma 2, French (3.4) and English (16), for every real
  p > 1 with constants uniform over translated rectangles. Exercise the
  result at p = 3/2 in the CIR verification client.

- Prove the low exponent estimate on an interior window under a small
  diffusion Lipschitz bound by duality and approximation of norming tests.

- Construct adjoint solutions for dense continuous tests and bound their
  spatial derivatives uniformly in the number of modes for every q > 2.

- Prove the interior divergence estimate in CIR Lemma 2 for p ≥ 2
  on the unit box. The constant is independent of the suprema of
  the solution and forcing.

- Prove the covering estimate in CIR Lemma 2, French (3.3) and
  English (15), for all positive real exponents and all initial laws.

- Prove French CIR (6.6) for the actual price flux and signed shifts.
  The estimate is uniform over price targets with common bounds and
  applies to every real p > 1 and spatial exponent 0 < s < 1.

- Prove English CIR Lemma 4 for arbitrary finite families of dyadic
  scales and C² homogeneous functions, including the derivative term
  in (53) and removal of the extra reference mass.

- Prove English CIR Lemma 5 for m > P + 2. Selecting every kth
  spatial scale gives the logarithmic split already for m ≥ P + 1
  with no extra power loss on classical targets.

- Prove English CIR Lemma 3 for all real smoothing scales in (0,1]
  and all real powers m ≥ P > 2. Both weighted bounds use one flux.

- Check equality of European call prices across the V5 and closed
  half-line CIR constructions for the same scalar data, including
  the first-moment setting of CIR Theorem 1(i).

- Extend French CIR Theorem 3 to any calibrated weak law under its
  weighted energy and boundary hypotheses. Allow either criterion on
  each strip and prove uniqueness at a prescribed conditional mean.
  Exercise the endpoint exponent 2/3 in the CIR client.

- Prove both weighted flux bounds of English CIR Lemma 3 on dyadic
  scales. Prove Proposition 3 and Theorem 2(ii) above 1/(2+ν) with a
  first factor moment, including uniqueness for a prescribed mean field.
  Extend the price pairing obstruction to positive spatial Hölder
  exponents below (1−ν)/2 in English CIR Proposition 6.
  Prove the positive-moment estimates and the logarithmic reduction
  (56)–(60) of Section 9.3. Control the discarded terms in (65) and
  prove the second telescoping limit (67) for the retained terms.
  Derive the mass, flux and source estimates (69)–(75) and both
  pairings in (76). Prove the local homogeneous chain rule for a
  finite family of CIR mass equations. Derive (68), transfer the
  time derivative, sum the five powers and absorb the source in (77).
  Prove English Theorem 3 for b > max(3, 1 + 1/ν), including strong
  realization and uniqueness with a fixed mean field.
  Prove the initial truncation bounds (37) and (39), joint narrow
  extraction and identification of both marginals with one initial moment.
  Prove the rigidity implication in Section 7.8 from countably many
  diagonal covariance tests, including recovery of the conditional mean.
  Prove the projected equation (40), the local compensation identity
  (41) and the covariance identities (42). Deduce concentration of the
  conditional law and mean along the extracted sequence.
  Prove convergence in measure of this pair and strong convergence of
  the means in L¹. Construct a calibrated solution to the nonlinear
  Fokker–Planck equation with a first initial factor moment.
  Derive the occupation density using a local quadratic estimate in
  the square root coordinate. Prove Theorem 1(i) on paths, including
  exact calibration and the true martingale property.

- Add [CIR boundary estimates](docs/CALIBRATION_CIR.md), the sharp inverse
  moment threshold, the trace obstruction, conditional mass compensation
  and the weighted and unweighted variational normalizations. Prove the
  full-horizon corrected moment equations, energy and initial bound.
  Construct both Lyapunov potentials, including the smooth superlinear
  construction for an integrable initial factor. Bound the price flux
  and absorb the weighted source uniformly over all finite ranks.
  Differentiate the partition in temperature, price and dual directions
  and identify the weighted energy of the size-biased root.
  Prove the full weighted bound (5.3) from the initial factor moment,
  with a common constant for all penalty parameters and test families.
  Derive the signed inequality (6.2) and the uniform unweighted bound
  (6.7) under the temporal score condition for every integer power at least two.
  Construct joint laws, extract a common narrow limit at all dates and
  prove the uniform tail and lower boundary layer estimates of Section 7.1.
  Bound conditional price translations through size-biased roots
  without requiring a second moment. Prove strong compactness of the
  joint densities and identify the limit law at almost every date. Pass
  the generator fluxes to the limit and prove (7.2) for all ambient tests.
  Construct a calibrated weak solution by superposition and Brownian
  reconstruction in both regimes, allowing zero initial factor.
  Prove Theorem 1 and the weak part of Theorem 2(i), including both
  distributional root derivative bounds (1.3) and (1.4).
  Prove pathwise comparison for nonnegative CIR factors, both Brownian
  rotations and realization on prescribed inputs from fixed-law uniqueness.
  Prove Lemma 5 from (8.1) via a shrinking-band estimate on the
  stopped price bracket and transfer with the exact conditional mean.
  Recover absolutely continuous root sections and the little-o endpoint
  cost in Section 8.2 for the limiting conditional densities.
  Prove Theorem 2(i) under the time score condition and the fixed-law
  criterion of Theorem 3(i) for compensated masses along a sequence.
  Prove the conditional criterion of Theorem 3(ii) including the critical
  exponent and the sufficient boundary profile condition.
  Bound regularized time scores from linear commutator estimates and
  the weighted fourth moment of the scalar price score.
  Identify the distributional time derivative and prove Corollary 1
  for both weak derivative criteria, including time-dependent probes.
  Prove Lemma 4 and derive (6.7), unweighted strip energy and strong
  realization under the dyadic flux criterion (6.3).
  Derive spatial Hölder control on price cylinders and uniform fractional
  flux estimates for zero-mean tests on every positive time band.
  Prove Theorem 2(ii) by constructing (6.3) at dyadic spatial scales
  for every uniformly Hölder spatial derivative of order in (1/2,1).
  Prove Proposition 2 by a Gaussian perturbation with a singular time
  derivative on a fixed interior box, for every exponent below one.
  Prove Proposition 3 for all nonnegative real time powers with a single
  price target, bounded conditional energies and exact gamma integrals.
  Prove Proposition 4 with exact Gaussian and gamma marginals, weighted
  energy, failure of all three comparison tests and a joint moment jump.
  Prove the homogeneous chain rule in Lemma 6 by spatial smoothing and
  a weighted weak limit for both flux terms.
  Construct a smooth dyadic approximation of log q in Lemma 7 under
  the weighted high score and flux moment, with time cost of order 1/l.
  Derive the moment and all constants uniformly for smooth targets with
  the same ellipticity and price Lipschitz bounds, including an explicit
  sufficient time power.
  Pass (6.2) to the physical gradients, retaining the signed temporal
  pairing in (10.1) with arbitrarily small slack and explicit fixed costs.
  Identify the affine CIR transform on the selected path law, bound
  its second moment and construct the quadratic approximations with
  the same two constants in (10.1) over the full target family.
  Prove (10.2) under (M), differentiate bounded moments of the biased
  law and absorb the signed log(M/L) term uniformly by integration by parts.
  Construct smooth compensated cutoffs, derive (10.3) and (10.4) on the
  physical sections, telescope the singular term and prove (10.10).
  Bound the ordinary and biased boundary masses, construct the dyadic
  log partition and localize the density increments as in (10.11).
  Prove (10.6), (10.12) and (10.13) for the explicit fluxes and sources
  and obtain all six layer estimates uniformly under (M).
  Prove the local budgets of Lemma 6, including (10.8), on the constructed laws.
  Derive (10.5) from the joint equation and apply Lemma 6 to obtain (10.7).
  Test the adjacent density, flux and source increments in each bin.
  Derive the two-index summation and absorption in §10.4 from the
  localized estimates and transfer identity, including the dispersion variant.
  Remove both cutoffs, transfer the signed pairing and prove the uniform
  energy bound of Theorem 4 under (M) for classical price regularizations.
  Extend the estimate to weak price equations by interior convolution
  and local convergence of the logarithmic time derivative.
  Construct a Steklov family and prove narrow extraction and calibration
  of every limiting price marginal in §10.5.
  Prove strong compactness of the regularized joint densities and pass
  the four fluxes and the joint equation to the limit at every maturity.
  Identify weak derivatives of both limiting roots and recover (1.4)
  with strongly convergent dual tests on compact interior boxes.
  Prove Theorem 4 under (M), including calibrated paths and strong
  realization for both admissible noise conventions.
  Prove the variant in §10.6 with inverse exponent above one under
  the uniform conditional dispersion bound (10.16).
  Prove Lemma 6 and Proposition 4 of the CIR extension. Compare calibrated
  paths sharing the reference conditional mean and identify the joint law
  of inputs and paths. Apply this to Theorem 2(i) and Corollary 1.
  Prove the exact first moment and (44). Extend the compactness and strong
  limit argument to one initial factor moment under bounded energy.
  Prove Corollary 2 of the CIR extension, including (82) and (83), for
  real positive moment orders with 1/b + 1/ν < 1.
- Add [V5 calibration results](docs/CALIBRATION_V5.md) on multiscale
  kernel comparison, dyadic score estimates, normalized coefficients,
  penalized conditional entropy and comparison at a fixed law.
- Prove weak and strong existence for the V5 class with a spatially
  Lipschitz target. Include the multiplicative and logarithmic examples,
  the physical conditional moment and the pointwise correlation rotation.
- Transfer the CIR transform to V5 loadings. Prove the positive-date
  conditional mean, sharp inverse moments and the index-three threshold
  for the expected integral of the squared reciprocal diffusion.
- Give one Borel conditional variance version at every integrable date,
  with discounted Lyapunov control and agreement in the occupation measure.
- Prove §2.5.4 for Jacobi variance with two independent boundary powers
  and the state-dependent correlation of the price and factor.
  Realize the same law on the original factor-driven pair as well.
- Prove §2.5.3 for one-factor Bergomi with arbitrary finite positive Borel
  input, including a pathwise integrability criterion at unit leverage.
  Identify the Gaussian factor marginal, the conditional forward curve
  and the mean calibrated variance.
- Prove §2.5.1 for Heston, 3/2 and mixed 4/2 in the CIR coordinate,
  with real moment orders and a deterministic-start corollary.
  Prove the reciprocal Itô formula and the strong three-halves SDE
  on prescribed factor-first Brownian inputs, including the sign change.
  Transport the occupation density and both Sobolev estimates locally
  on positive variance strips in the new coordinates.
  Add the price-first realization and direct three-halves parameters.
  Include the CIR client and its transitive axiom audit in verify.sh.
- Prove weak and strong lognormal SABR calibration in §2.5.2 and equality
  of European call prices across calibrated models in (E2).

## 2.3.0 — 2026-12-20

- Add a [second proof of calibrated weak existence](docs/PREUVE_DIRECTE.md)
  on an open factor interval. It evolves the moment equations from time
  zero and uses compactly supported tests on the plane. Both proofs have
  the same Lean statement and remain available.
- Prove local Sobolev regularity of the logarithm of the conditional
  moment on compact price intervals away from time zero, under the weak
  existence assumptions.
- Give a [strong realization of the selected law](docs/EXISTENCE_FORTE.md)
  when the factor drift, diffusion and correlation depend only on time
  and factor, and the factor equation has pathwise uniqueness for the two
  prescribed Brownian drivers. This preserves the exact conditional moment,
  all price marginals, true martingality and both density estimates.
  The comparison is restricted to the selected law.
- Treat the [positive multiplicative factor](LSV/Autonomous/Application.lean)
  with volatility $\sigma y$. Initial moments of orders $m$ and $-m$ for
  $m>2$ give the Sobolev range $1<r<2m/(m+2)$. The weak result allows
  price-dependent correlation. Time-only correlation gives a strong
  realization under the same moment conditions.
- Add [direct proof](verification/DirectAxioms.lean) and
  [strong realization](verification/AutonomousAxioms.lean) audits.

## 2.2.0

- Derive [three calibrated weak-existence corollaries](docs/INTERVAL_COROLLARIES.md)
  from the general theorem of 2.1.0. Import `LSV.Corollaries` for the
  full-state real and positive profiles and time-dependent Heston–LSV.
- Prove the positive case under a local Feller bound. The initial inverse
  moments have orders $0<p<\nu-1$. A single solution satisfies both
  Sobolev estimates over the entire open range of exponents.
- Keep the existing specialized proofs and their interfaces. Check the
  proof dependencies, deterministic starts, transitive axioms and
  [joint imports](verification/Coexistence.lean).
- Add a [French guide](docs/COROLLAIRES.md) and a checked
  [two-regime example](verification/DeuxRegimes.lean) with Feller index 2.

## 2.1.0

- Prove [calibrated weak existence on an open factor interval](docs/OPEN_INTERVAL.md)
  in `LSV.Interval.GeneralTheorem`. The factor coefficients may depend on time,
  log price and factor. One path law supplies the stochastic equations,
  confinement, exact conditional moment, all-maturity calibration, true
  price martingale and both whole-plane Sobolev estimates.
- Audit the interval proof and its axiom dependencies in the verification
  suite. The existing model-specific declarations retain their interfaces.

## 2.0.0

- Organize the public library by mathematical discipline and retain the established
  import paths. Give selected generic and calibrated results one documented Lean name.
  The [rename manifest](verification/declaration-renames.json) lists the affected spellings.
- Extract independent Brownian, martingale, restart, analysis and measure-theory
  modules. Add descriptive entry points to calibrated realization and periodic
  comparison theorems.
- Carry forward calibrated weak and strong realization, positive-factor and
  Heston existence, flux estimates and the certified classes of uniqueness.
- Add an exhaustive compiled reference, transitive axiom protection, permanent
  scientific IDs and a deterministic offline knowledge index.
- Add disciplinary guides, standalone applications and a verified local retrieval
  and proof benchmark.

See [migration and compatibility](docs/MIGRATION_2.0.md).

## 1.0.0

- Provide calibrated weak existence and strict log-price density positivity
  on the same path law for general and point initial conditions.
- Expose independent mathematical foundations and thematic entry points for
  conditioning, weak regularity, scalar diffusions and periodic existence.
- Make DufetelleMath installable as a Git dependency with pinned Lean and Mathlib.
- Provide a scientific catalogue, searchable API reference, compiled
  examples and compatibility checks for historical imports and declarations.

## 0.2.0

- Assemble real-factor G0 calibrated weak existence and provide its scientific
  catalogue and axiom checks.

## 0.1.0

- Formalize analytic estimates and a global Fokker–Planck construction.
