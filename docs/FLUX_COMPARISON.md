# Comparing calibrated laws

The [direct point-start argument](POINT_CUMULATIVE.md) gives an analytical path-law comparison for two bounded multiplier classes. Its Lean lemmas cover only the algebraic estimates.

The comparison estimates use the public hypotheses in
[V5](../LSV/Calibration/V5/Hypotheses.lean) for the target, potential,
directions and bounds. In particular the target may depend measurably on
time and is uniformly Lipschitz in the price variable. The multiplier and
the factor coefficients can depend on time, price and the factor.

```lean
import DufetelleMath.MathematicalFinance.FluxComparison

open LSV.Calibration.Comparison

#check v5_law_flux_stability
#check v5_law_price_stability
#check LawPair.priceRate_eq
#check calibratedTailDifference_mixed_Icc
```

## Four fluxes

Fix a common base measure $\nu$, for instance $dt\,Q_t(dx)$ on a
measurable set of dates. A `LawPair` at a base point records $(t,x)$ and
two probability measures $\mu_i$ on the factor interval. Set

$$
M_i=\int V(t,x,y)\,d\mu_i(y),\qquad
A_i=a(t,x)\frac{V(t,x,y)}{M_i},\qquad
J_i=(A_i\mu_i,b\mu_i,\eta^2\mu_i,\rho\eta\sqrt{A_i}\mu_i).
$$

The norm is the mass of the variation measure of a signed difference.
For the vector of fluxes, sum the four norms. There is no factor of $1/2$.
Write $K=\sum_i\int R(t,y)\,d\mu_i(y)$ and $D=\|\mu_1-\mu_2\|_{\rm TV}$.
For $h<\beta<\beta^*$ put

$$
\alpha=\min\left(1-\frac1h,
\left(1-\frac{1}{2h}\right)\left(1-\frac1\beta\right)\right).
$$

[LawComparison](../LSV/Calibration/Comparison/LawComparison.lean) proves
the disintegrated estimate

$$
\int \|J_1-J_2\|_{\rm TV}\,d\nu
\le C\left(\int K\,d\nu\right)^{1-\alpha}
\left(\int D\,d\nu\right)^\alpha.
$$

The constant is uniform in the base measure and the pair of laws.
`v5_law_price_stability` gives the stronger exponent $1-1/\beta$ for
the price variance component alone. `LawPair.priceRate_eq` cancels the
geometric scale of V5 in each price rate.

The law theorems require admissible times, integrable costs on almost
every fibre, an integrable aggregate cost, and almost everywhere strong
measurability of the two variation norms on the base. The proofs derive
integrability of the discrepancies and of the four component densities.
The conditional laws may have atoms and need not be mutually absolutely
continuous.

1. [RadonNikodym](../LSV/Calibration/Comparison/RadonNikodym.lean)
   uses the sum of the laws on each fibre and transports weighted signed measures.
2. [V5Flux](../LSV/Calibration/Comparison/V5Flux.lean) derives ratio and
   growth bounds from V5. It constructs two positive, finite normalizing moments.
3. [FluxStability](../LSV/Calibration/Comparison/FluxStability.lean)
   handles their ordering, the square root in the covariance and the outer
   Hölder estimate on arbitrary measure spaces.
4. [FluxVariation](../LSV/Calibration/Comparison/FluxVariation.lean)
   identifies the integrated absolute differences with the four variation masses.

For jointly measurable densities relative to a fixed factor reference,
`v5_density_flux_stability` derives measurability of the two discrepancies.
[TotalVariation](../LSV/Calibration/Comparison/TotalVariation.lean) also
expresses the input as the variation of the joint signed difference when
both densities are integrable over the product. The
[example](../Examples/FluxComparison.lean) shows that a bound
$A e^{-c/t}$ on this input and a uniform bound $K_0$ on the cost imply
a flux bound $C K_0^{1-\alpha} A^\alpha e^{-\alpha c/t}$.

## Local comparison and initial time

| Source | Formal statement | Inputs that still matter |
| --- | --- | --- |
| [TailIdentity](../LSV/Calibration/Comparison/TailIdentity.lean) and [Coercivity](../LSV/Calibration/Comparison/Coercivity.lean) | Fubini identifies the difference of two tilted tails. The mixed estimate retains the fraction $(1-L(u-l)/b-r^2)/2$ of the quadratic energy. | The extended profile is an integral primitive with lower bound $b>0$, slope bounded by $L$ on $[l,u]$ and $L(u-l)/b<1-r^2$ for the correlation bound $r$. |
| [ExponentialTails](../LSV/Calibration/Comparison/ExponentialTails.lean) | Conditional powers, inverse moments and an explicit time interval with $y_0/2\le M\le 3y_0/2$. | A weighted conditional tail estimate for $V^p+V^{-1}$ outside a prescribed band. |
| [PrimitivePairing](../LSV/Calibration/Comparison/PrimitivePairing.lean) and [InitialTrace](../LSV/Calibration/Comparison/InitialTrace.lean) | The rectangular primitive pairs with the transposed integral test. Smoothing bounds local density differences. Separate local and tail bounds control total variation. | The kernel representation, local density and modulus hypotheses, primitive energy and relevant tail bounds are inputs. |
| [StationaryDissipation](../LSV/Calibration/Comparison/StationaryDissipation.lean) | The stationary excess equals an integral of a weighted square. Its vanishing characterizes equality almost everywhere. A scalar rigidity theorem treats negative times. | The stationary identity uses balance, support, mass and integrability conditions. The rigidity theorem assumes an energy inequality and a criterion relating small dissipation to near-minimal energy. |

The page numbers in source comments refer to the exploratory note
`LSV_Variance_Generale.pdf`, in particular pages 53–58 and equation (54).
The note is separate from the published calibration preprint.
The estimates do not construct the disintegration of an arbitrary weak
solution, derive its Lyapunov bound by stopped Itô calculus, or establish
the stochastic hypotheses of the initial comparison. The sublinear
exponent does not yield a Grönwall estimate. Nonlinear uniqueness in law
under (H), (L) and (C) remains outside these theorems.

## Conditional comparison by characteristic functions

[Frequency](../LSV/Calibration/Comparison/Frequency.lean) treats a separate
small-contrast class. The theorem `Frequency.law_eq_of_tilted_energy`
takes two families of probability measures on the real line over a finite
base measure. At each base point the same positive profile has the form
$V(y)=1+\sum_i c_i e^{i\omega_i y}$, with fixed finitely many shifts and
$|c_i|\le w_i$. Put $d=\sum_i w_i$. The two tilted measures use their own
integrals of $V$ as denominators.

For each real frequency $k$, let $u_k$ be the modulus of the difference
of the original characteristic functions and $e_k$ the modulus of the
change in this difference after tilting. Assume a common $C\ge 0$ with

$$
\int u_k^2 \le C\int e_k u_k, \qquad 3Cd<1-d.
$$

Lean proves that the two original measures agree almost everywhere on
the base. The proof estimates shifts, takes the supremum of the squared
norms and uses the rational frequencies to obtain a common full-measure
set. The [cosine example](../Examples/FluxComparison.lean) derives the
spectral assumptions from a uniform amplitude bound.

The displayed energy comparison must still be supplied by an evolution
argument. The theorem gives neither equality at exceptional dates nor
equality on path space. The finite spectrum and smallness restrictions
apply only to this conditional reduction.

See [Spectral comparison](SPECTRAL_COMPARISON.md) for the mode evolution proof and the separate analytical application.

The [correlated comparison](CORRELATED_COMPARISON.md) derives a sufficient spectral bound for a price-dependent factor and separates the formal and analytical steps.

The [weighted tail argument](WEIGHTED_TAILS.md) uses monotonicity of the tilted tail to improve coercivity without a finite spectrum.

The [log-variance coordinate](LOG_VARIANCE.md) improves the ratio range for fixed monotone profiles and identifies an obstruction for diagonal weights.

The [rank-one correction](RANK_ONE.md) extends the range beyond the common diagonal obstruction.

The [shifted price resolvent](VARIABLE_DIFFUSION.md) allows spatially varying, uniformly elliptic factor variance.

The [measure commutator](BOUNDARY_DIFFUSION.md) handles autonomous degenerate factor variance at zero correlation.

**Scope correction.** The [price moment obstruction](MOMENT_OBSTRUCTION.md) proves incompatibility of the following conditional criteria with full-support autonomous factors for the unbounded profiles specified there.

The [affine tail estimate](AFFINE_TAIL.md) allows an unbounded price multiplier under conditional tail bounds.

The [two power weights](POWER_TAIL.md) allow a vanishing intercept under conditional concentration.

The [one-sided comparison](ONE_SIDED_TAIL.md) clips the power weight and controls only the negative part of the pairing.

The [three-level certificate](THREE_LEVEL.md) rules out a fixed positive definite quadratic flux pairing on arbitrary sections even for a bounded smooth multiplier.

The [signed mixed derivative split](ENTROPY_SPLIT.md) gives a relative entropy comparison under conditional score bounds, with a smooth calibrated example.

The [reference-density metric](REFERENCE_METRIC.md) compares arbitrary calibrated weak competitors with a log-Lipschitz reference, including path laws.

The [approximate reference](APPROXIMATE_REFERENCE.md) permits a point initial factor and needs no derivatives of the actual conditional density.

The [factor resolvent](FACTOR_RESOLVENT.md) replaces density regularity by a continuity condition on conditional measures.

The [local transport proxy](TRANSPORT_PROXY.md) permits unbounded centers and removes compactness of the conditional range.

The [critical integral criterion](CRITICAL_PROXY.md) replaces continuity with bounds on conditional test fluxes and identifies the exponent gap.

The [heat potential test](HEAT_POTENTIAL.md) permits integrable losses with uniformly small short-time heat averages.

The [past potential test](PAST_POTENTIAL.md) connects a local entropy balance with the critical comparison argument.

The [parabolic commutator](PARABOLIC_METRIC.md) avoids time and price differentiation of the metric and removes the Dini condition in the entropy application.

The [frozen profile argument](BLOW_UP.md) excludes nonconstant backward similarity profiles at arbitrary finite contrast.

The [cumulative level argument](LEVEL_METRIC.md) treats all ancient frozen profiles when the logarithmic contrast is below two.
The [logarithmic level metric](LOG_LEVEL.md) extends the bound to pi and identifies the limit of this metric.

## Verification and provenance

```sh
lake build DufetelleMath.MathematicalFinance.FluxComparison Examples.FluxComparison
lake env lean verification/ComparisonAxioms.lean
```

The [audit](../verification/ComparisonAxioms.lean) checks transitive
axioms of the comparison modules and example, including private helpers.

The proofs use Romain Dufetelle's [DufetelleMath 2.4.0](https://doi.org/10.5281/zenodo.25682936),
base commit `098b7111a13a709a563a6a9c47587afa3a1b8084`, including
`V5.Bounds.normalized_powers`. For the assumptions and normalization see
Romain Dufetelle, [Exact Calibration of Local Stochastic Volatility Models](https://doi.org/10.5281/zenodo.25661614),
§§2.1–2.2, equations (7), (10) and (11). The localized square-root form
of Hölder follows the approach of `LSV.real_L2_integral_product_bound`.
