# Heston–LSV

Import `LSV.MainTheorems.HestonCalibratedWeakExistence`. Its two entry points are
`LSV.Heston.heston_calibrated_weak_existence` for a joint initial law and
`LSV.Heston.heston_calibrated_weak_existence_point` for a deterministic initial
state. They are also available through `import LSV`.
[Lean statements](../LSV/MainTheorems/HestonCalibratedWeakExistence.lean)

## Hypotheses

The horizon is finite and positive. The local variance $a(t,x)$ is Borel and
bounded above and away from zero. It has bounded first and second weak
derivatives in $x$ and a spatially continuous representative for almost every
$t$. Time dependence may be Borel.
[Coefficient assumptions in Lean](../LSV/Heston/Approximation/Coefficients.lean)

For the CIR factor, the parameters `kappa`, `theta`, and `xi` are positive and
the constant correlation satisfies $|\rho|<1$. With
$\nu=2\kappa\theta/\xi^2$, the strict Feller condition is $\nu>1$.
The general initial law is supported on positive factor values. It has finite
$\mathbb E[e^{X_0}]$, finite positive integral moments of the factor, and
finite inverse moments $\mathbb E[Y_0^{-s}]$ for $0<s<\nu$. The two initial
coordinates may be dependent. For a point initial law, the moment conditions
follow from $Y_0>0$.

## Estimates with weaker initial assumptions

The selected cutoff laws satisfy
$\mathbb E[(Y_t^n)^{-p}] \le C\,\mathbb E[(t+Y_0^n)^{-p}]$
for $0<p<\nu$ and $0<t\le T$. This gives uniform bounds on every
positive-time window for any positive initial factor law. The selected
periodic laws inherit those bounds on the same windows.
[Positive-time bound](../LSV/Heston/CIR/InverseMomentSmoothing.lean) ·
[Periodic transfer](../LSV/Heston/Estimates/PeriodicMoments.lean)

For $1<p<\nu$, the time integral is bounded by a constant times the
initial inverse moment of order $p-1$. The same single moment controls
the occupation power budgets for log-factor drift and variance. The time-integrated log drift and
log variance regularisation defects tend to zero without any initial
inverse moment. These estimates apply to the cutoff construction. The
existence theorem for a general initial law still has the hypotheses
stated above.
[Occupation bound](../LSV/Heston/CIR/InverseMomentOccupation.lean) ·
[Generator budgets](../LSV/Heston/Estimates/ConditionalBudgets.lean) ·
[Coefficient defects](../LSV/Heston/CIR/DefectWithoutInitialInverse.lean)

For every $\alpha>0$, the single moment $\mathbb E[Y_0^{-\alpha}]<\infty$
also suffices for tightness of the joint approximation path laws, given
the positive moments in the existence theorem. A joint occupation estimate
conditions on time and log price to control the calibrated price coefficient.
The extracted law on continuous paths has the prescribed initial trace.
[Price occupation budgets](../LSV/Heston/Estimates/OccupationPriceBudget.lean) ·
[Path tightness](../LSV/Heston/Limits/PathTightness.lean)

## Conclusions

On one continuous path law, the stochastic equations use the original CIR
drift and diffusion and the exact local variance quotient
$a(t,X_t)Y_t/M(t,X_t)$, where $M(t,x)$ represents the conditional factor
mean given the log price. The Brownian product compensated by $\rho t$
is a martingale. At every time the log-price marginal equals that of the
scalar local-volatility diffusion, and $e^{X_t}$ is a true martingale.
[Stochastic equations in Lean](../LSV/Heston/Model/WeakSolution.lean)

The occupation density in physical coordinates has both weak spatial
derivatives integrable on each positive-time window. Its $1/r$ root and
its weak spatial derivatives belong to $L^r$ there for
$1<r<2\nu/(1+\nu)$, with integrals taken over all of $\mathbb R^2$.
[Regularity in Lean](../LSV/Heston/Model/SobolevRegularity.lean)

The theorem concerns weak existence and the stated regularity. Uniqueness
and strong existence for the coupled Heston–LSV equation remain open in
this development. [Compiled examples](../Examples/Heston.lean) check the
regularity range at $\nu=3/2$ and for $\nu>1$ arbitrarily close to one.

## Proof structure

1. [Approximation](../LSV/Heston/Approximation/CalibratedLaws.lean) constructs
   cutoff laws with a common scalar marginal.
2. [CIR moments](../LSV/Heston/CIR/UniformMoments.lean) and
   [periodic estimates](../LSV/Heston/Estimates/EntropyEnergy.lean) control
   the factor weights and entropy dissipation.
3. [Common occupation limit](../LSV/Heston/Limits/CommonOccupation.lean) and
   [flux convergence](../LSV/Heston/Limits/CalibratedFluxes.lean) identify
   the calibrated coefficients on that same limit law.
4. [Stochastic reconstruction](../LSV/Heston/Model/WeakSolution.lean) and
   [Sobolev transport](../LSV/Heston/Model/SobolevRegularity.lean) give the
   physical equations and density regularity.
