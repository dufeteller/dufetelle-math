# Formal scope of calibrated weak existence

## Model

The G0 theorem constructs a weak solution with log-price $X$ and a
real-valued factor $Y$. It uses the factor drift $b(t,Y_t)$ and diffusion
$\eta(t,Y_t)$. With $v(t,x,y)=e^{\ell(t,x,y)}$, the effective price
variance is
$$
A(t,x,y)=\frac{a(t,x)v(t,x,y)}{M(t,x)}.
$$
Here $M(t,X_t)$ represents the conditional expectation of
$v(t,X_t,Y_t)$ given $X_t$. The log-price drift is $-A/2$ and the
correlation of the Brownian drivers is prescribed by $\rho(t,x,y)$.

| Initial condition | Declaration |
| --- | --- |
| Joint initial law with the moments below | [`calibrated_weak_existence`](../LSV/MainTheorems/CalibratedWeakExistence.lean#L101) |
| Deterministic initial point | [`calibrated_weak_existence_point`](../LSV/MainTheorems/CalibratedWeakExistence.lean#L124) |

Both declarations are available from `LSV.MainTheorems.CalibratedWeakExistence`.

## Hypotheses

The horizon is finite with $T>0$. The coefficient functions are Borel.

| Coefficient | Bounds on the horizon |
| --- | --- |
| Local variance $a(t,x)$ | Uniformly bounded above and away from zero |
| Factor diffusion $\eta(t,y)$ | Positive and bounded above, with sub-Gaussian growth of $\eta^{-1}$ |
| Factor drift $b(t,y)$ | Sub-Gaussian growth and a one-sided bound $yb(t,y)\le C_d(1+y^2)$ |
| Log variance $\ell(t,x,y)$ | For every $\epsilon>0$, $\lvert\ell(t,x,y)\rvert\le C_\epsilon+\epsilon y^2$, uniformly in $t,x$ |
| Correlation $\rho(t,x,y)$ | Uniformly bounded in absolute value by some $\rho_*<1$ |

Sub-Gaussian growth here means a bound $C_\epsilon e^{\epsilon y^2}$ for
every $\epsilon>0$, uniformly in the other variables. The weak derivative
bounds below hold almost everywhere.
[Coefficient record](../LSV/OriginalPeriodicCoefficientAssembly.lean)

The spatial derivative record requires weak derivatives of $\eta$ in
$y$, of $\ell$ in $x,y$, and of $\rho$ in $y$, with measurable
representatives and sub-Gaussian growth bounds. The terminal theorem
also supplies two bounded weak spatial derivatives of $a$ and an
almost-everywhere-in-time spatial continuity assumption on $a$.
[Derivative record](../LSV/Classical/OriginalSourceDerivativeGrowth.lean)
[Terminal statements](../LSV/Classical/OriginalCalibratedWeakExistence.lean)

The general-law theorem requires $\mathbb E[e^{X_0}]<\infty$ and
$\mathbb E[e^{2\lambda Y_0^2}]<\infty$ for some $\lambda>0$ supplied as an
input. The point-state theorem uses the Dirac law and derives
both moment hypotheses. The [constant-coefficient example](../Examples/ConstantCoefficients.lean)
checks the remaining hypotheses on a concrete class for every positive
horizon and every deterministic initial state. The
[variable local variance example](../Examples/VariableLocalVariance.lean)
checks them for a sinusoidal local variance as well.
[Terminal statements](../LSV/Classical/OriginalCalibratedWeakExistence.lean)

## Conclusions

On the same joint path law, Lean proves the stochastic equations,
exact scalar-marginal calibration at every time, the true martingale
property of the discounted price, strict positivity of the log-price
density at positive times, and Sobolev regularity of occupation density
roots for $1<r<2$ on positive-time intervals. The sections below specify
the probability law, the conditional moment and the regularity quantifiers.

### The common probability law

The terminal produces a density curve `C`, a generator-flux certificate
`H` for `C`, and a reconstructed SDE law `S` for that same pair. The
canonical law `P = S.covarianceLaw.pathLaw` lives on
`C([0,T], ℝ × ℝ)`. Its time-zero law is the prescribed initial law, its
one-time marginals equal the curve's marginals at every time, and its
occupation measure has the space-time density `C.density`. Compactly
supported smooth generator tests give true martingales on the natural
filtration. The continuous compensated coordinates and their covariance
compensators satisfy local martingale identities on the relative
completion of that filtration.
[Covariance path-law certificate](../LSV/Classical/OriginalGlobalCovarianceLaw.lean)

### Conditional moment and variance

The same density supplies $M$ through a Borel completion of the fibre
quotient. The completion uses the quotient when it is positive and uses
the value one otherwise. Measurability and positivity everywhere follow
from that definition and the measured fibre integrals. The substantive
identification is that for almost every time with respect to Lebesgue
measure restricted to $[0,T]$, the random variables
`exp (ell (t, X_t, Y_t))` and `M (t, X_t)` are integrable under `P` and
$$
M(t,X_t) = \mathbb E_P[\exp(\ell(t,X_t,Y_t))\mid \sigma(X_t)]
\quad P\text{-almost surely}.
$$
This identifies the completed conditional moment up to null sets in
the stated time and path measures. Pointwise positivity applies to the
chosen version of the conditional moment.
[Conditional moment](../LSV/Classical/OriginalWholeSpaceConditionalMoment.lean)
[Borel completion](../LSV/BorelCompletedCalibration.lean)
[Conditional expectation on path space](../LSV/Classical/OriginalWholeSpaceProcessConditioning.lean)
[Effective variance](../LSV/Classical/OriginalWholeSpaceCovariance.lean)

### Brownian drivers and stochastic equations

The two real drivers are finite-horizon Brownian motions relative to the
same completed filtration and the same law `P`. Each has Gaussian
increments independent of the full past sigma-algebra of that filtration.
Their correlation is expressed by the martingale
$W_t B_t-\int_0^t \rho(s,X_s,Y_s)\,ds$. This is the product compensator for the prescribed, possibly
state-dependent correlation.
[Brownian predicate](../LSV/FiniteHorizonBrownian.lean)
[SDE path-law certificate](../LSV/Classical/OriginalGlobalSDE.lean)

The displayed SDE certificate gives, on a single full-probability event
and for every $t\in[0,T]$,
$$
\begin{aligned}
X_t &= X_0-\tfrac12\int_0^t A(s,X_s,Y_s)\,ds + I^X_t,\\
Y_t &= Y_0+\int_0^t b(s,Y_s)\,ds + I^Y_t.
\end{aligned}
$$
The two continuous integrals have local unit-clock certificates against
$W$ and $B$, with integrands $\sqrt A$ and $\eta$, respectively.
The certificates include stopping times exhausting the horizon and finite
stopped integrals constructed through the completion of adapted elementary
sums. The stopped martingale and compensator properties accompany that
construction.
[SDE equations](../LSV/Classical/OriginalGlobalSDE.lean)
[Local integral](../LSV/LocalizedGlobalItoIntegral.lean)
[Stopped pieces](../LSV/LocalizedBracketPieceGluing.lean)

### Calibration and regularity

The scalar target is constructed on a scalar path space with its own law
`Q`, Brownian driver and scalar Itô solution. For every $t\in[0,T]$, the
$X_t$ law under `P` equals the scalar time-$t$ law under `Q`. The
claim is an identity of one-time marginals. A single jointly Borel
function $q(t,x)$ represents the log-price densities on $0<t\le T$ and is
strictly positive there for every $x\in\mathbb R$. The true-martingale conclusion
for $\exp(X_t)$ uses the same planar law `P` and its relatively completed
natural filtration. The local martingale property and constant
expectation are established separately.
[Assembled conclusions](../LSV/MainTheorems/CalibratedWeakExistence.lean)
[Scalar solution](../LSV/ScalarItoSolution.lean)
[Price martingale](../LSV/Classical/OriginalGlobalPriceMartingale.lean)

For every $0<\delta<T$, the curve has two integrable weak spatial
derivatives on the slab $[\delta,T]\times\mathbb R^2$, with the
corresponding directional identities for almost every time in the slab.
For every $1<r<2$, the same density's $r$-th root and both of its
specified weak spatial gradients belong to $L^r$ on the slab. The
initial law can be a Dirac law. The theorem gives space-time density and
positive-time Sobolev assertions with the quantifiers above.
[Root regularity](../LSV/Classical/OriginalWholeSpaceRootRegularity.lean)

The kernel checks the formal construction and these precise conclusions.
The G0 terminals concern weak existence on the constructed probability
spaces. Coupled strong existence, uniqueness, and other coefficient
classes require separate theorems.

## Proof structure

1. [Scalar target](../LSV/Scalar/TargetDiffusion.lean) constructs the
   diffusion whose time marginals specify calibration.
2. [Periodic weak existence](../LSV/Periodic/WeakExistence.lean) constructs
   coupled densities with the prescribed marginal. [Entropy](../LSV/Time/EntropyAndCompactness.lean)
   controls their gradients and compactness.
3. [Whole-space extraction](../LSV/Classical/OriginalGlobalDensityExtraction.lean)
   produces a common limiting density. [Conditioning and fluxes](../LSV/Calibration/ConditioningAndFlux.lean)
   identify the conditional moment and the calibrated coefficients.
4. [Stochastic reconstruction](../LSV/Classical/OriginalGlobalSDE.lean)
   builds the Brownian drivers and equations on the joint law.
   [Regularity](../LSV/Classical/OriginalWholeSpaceRootRegularity.lean)
   and the [price martingale](../LSV/Classical/OriginalGlobalPriceMartingale.lean)
   complete the conclusions for that law.

## Comparison with the published theorem

The reference is Theorem 2.1 and equations (2.8)–(2.13) of Dufetelle's
manuscript, together with the coefficient section of Chapter 4 in the
companion book. This comparison uses manuscript version 1.0 and book
version 0.21.
[Manuscript](https://doi.org/10.5281/zenodo.23594980)
[Companion book](https://doi.org/10.5281/zenodo.23647895)

| Published item | Formal counterpart and scope |
| --- | --- |
| H1, locally elliptic variance and spatial derivatives | The chosen spatial representatives in H1 give the terminal's almost-everywhere time continuity condition. The two measurable weak-derivative fields and their essential bound are explicit inputs in Lean. |
| H2–H5, factor drift and diffusion, log variance and correlation | The values and growth bounds appear in the coefficient record. The derivative record uses distributional identities for the same spatial directions as the manuscript. Its hypotheses concern the measurable weak derivatives. Transferring a manuscript coefficient from the stated spatial representatives to these Lean fields is part of the mathematical interpretation. |
| Joint initial law, equation (2.8) | The formal general-law terminal needs one Gaussian factor moment and the first exponential moment of the log-price. The stated all-order moments in (2.8) imply these two requirements. The terminal accepts dependence between the coordinates. |
| Conditional moment, equations (2.11) and (2.13) | The terminal uses the normalized variance and proves conditional expectation for almost every time and almost every path. Since the representative depends on the price coordinate, this is the path-space formulation of the conditional-law identification in Theorem 2.1. The deterministic scaling lemma below handles the exact quotient. |
| Quadratic covariation and the stochastic equations | The certificate gives the martingale characterization of the cross compensator together with both locally constructed stochastic integrals and a single event for the two equations at all times. |
| Scalar price calibration at positive times | The marginal identity is stated for every time in the closed interval, including the initial law. The scalar score-density certificate supplies a nonnegative density at every positive time. The curve theorem `WholeSpaceDensityCurve.exists_positive_price_density` establishes a Borel density positive at every price and positive time for the same joint curve. The theorem `OriginalSDEPathLaw.exists_positive_price_density` transfers that density to the canonical price marginal on the constructed SDE law. |
| Space-time density and Sobolev regularity, equation (2.12) | The occupation measure uses the constructed density. On each positive-time slab the formal derivative and root estimates are written as product-space integrability, with weak spatial test identities and almost-everywhere time sections. This is the directional formulation of the published Sobolev assertion. |
| True price martingale | The terminal proves a martingale under the same joint path law and the same completion of the natural filtration as the SDE certificate. |

[Formal coefficient record](../LSV/OriginalPeriodicCoefficientAssembly.lean)
[Formal terminal](../LSV/Classical/OriginalCalibratedWeakExistence.lean)
[Positive price density of the joint curve](../LSV/Classical/OriginalPositivePriceMarginal.lean)
[Scalar Gaussian-mixture construction](../LSV/ScalarEulerPositiveGaussianDensity.lean)

For the manuscript's deterministic factor $c(t)=\exp(c_0(t))$, the Lean
theorem `LSV.Calibration.conditional_moment_time_scale` preserves the
almost-everywhere time identity with conditional moment $c(t)M(t,X_t)$.
The theorem `CalibratedSDEConclusions.rescale_conditional_variance` applies
this calculation to the canonical path law. It gives the measurable
positive rescaled moment and pointwise equality of the effective variance. This calculation uses time-slice integrability.
The manuscript's distinction between normalized and unnormalized
time-integrated bounds still applies. The new lemma is reusable
independently of the G0 construction.
[Deterministic scaling](../Foundations/MeasureTheory/ConditionalScaling.lean)
