# Calibrated equations and scope

## Selected weak laws and their realization

Write $X_t$ for the log price, $Y_t$ for the factor, and $v(t,x,y)>0$
for the variance shape. On a calibrated law the conditional moment
$M(t,x)$ is a measurable version of $E[v(t,X_t,Y_t)\mid X_t=x]$.
The variance is $k^2=a(t,x)v(t,x,y)/M(t,x)$. The model gives the
integral equations corresponding to

$$
\begin{aligned}
dX_t &=-\tfrac12 k^2\,dt+k\,dA_t,\\
dY_t &=b(t,Y_t)\,dt+\sigma(t,Y_t)\,dB_t,\\
d\langle A,B\rangle_t &=\rho(t,X_t,Y_t)\,dt.
\end{aligned}
$$

Here $a$ is the local variance, $A,B$ are the original Brownian drivers
and the state stays in $\mathbb R\times I$ for the chosen open factor
domain $I$. A weak solution includes the probability space, filtration,
adapted continuous trajectories and localized stochastic integrals.
The integral certificates include a sequence of stops, the
squared-integrand clock and trajectorywise finite energy.

For strong realization of a specified law, the local variance is uniformly
elliptic and bounded, its spatial sections are continuous almost everywhere
in time, and two measurable spatial weak derivative fields are essentially
bounded on the horizon. Correlation is bounded in absolute value by some
$r<1$. On each compact subset of $\mathbb R\times I$, uniformly over the time
horizon, $\sqrt v$ is bounded and $\sqrt v,\rho$ are Lipschitz in the price
coordinate at fixed factor. The one-dimensional factor equation must have
local pathwise uniqueness among the stated integrable-drift solutions.

For the reciprocal moment, take $F=M^{-1/2}$. For each $R>0$ and
$0<s\le t\le T$ use the spatial interval $[-R-1,R+1]$. For some $p>1$, the
theorem requires measurable representatives $G,D$ on this slab with
$G=F$ almost everywhere, $G(u,\cdot)$ absolutely continuous with derivative
$D(u,\cdot)$ for almost every $u$, and

$$
\operatorname{ess\,sup}_{u\in(s,t]}\int |G(u,x)|^p\,dx<\infty,
\qquad \int_s^t\left(\int |D(u,x)|^p\,dx\right)^{2/p}du<\infty .
$$

The slab may determine its own bounds and representatives. Calibration
and the weak Itô equations identify the marginal as a solution of the
scalar forward equation for diffusion variance $a$ and drift $-a/2$,
with its original initial law. On a prescribed target base use an initial
state with the same joint law and an adapted Brownian pair with independent
Gaussian increments relative to its joint past. The realization constructs
a measurable adapted function of that state and pair. Its state path law and
conditional moment are inherited from the source law. The local comparison
gives pathwise uniqueness for the same fixed moment and prescribed price curve.

[Calibrated realization](../LSV/StrongExistence/CalibratedLogRealization.lean) ·
[Mixed norm definition](../LSV/StrongExistence/CalibratedExponentialRealization.lean)

## Real and positive profiles

For the real profile write $v=e^\ell$. Its coefficient bounds include
measurable positive bounded scalar variance and factor diffusion,
$yb(t,y)\le C_d(1+y^2)$, and a sub-Gaussian growth bound
$C_\varepsilon e^{\varepsilon y^2}$ for $|b|$ and $1/\eta$ for each
$\varepsilon>0$. The log variance obeys
$|\ell(t,x,y)|\le C_\varepsilon+\varepsilon y^2$. The weak spatial
derivatives $\eta_y,\ell_x,\ell_y,\rho_y$ are measurable and obey
sub-Gaussian bounds on their domains. The initial law needs
$E[e^{X_0}]<\infty$ and $E[e^{2\lambda Y_0^2}]<\infty$ for a positive
$\lambda$. The strong profile also uses the section regularity stated
by the [real-profile theorem](../LSV/StrongExistence/RealProfileStrongExistence.lean).
The weak coefficient class in the [real-factor guide](G0_FORMAL_SCOPE.md)
keeps its original contract.
[Spatial source derivatives](../LSV/Classical/OriginalSourceDerivativeGrowth.lean)

For the positive profile the factor drift and diffusion scale satisfy
$A-By\le b(t,y)$, $|b(t,y)|\le C_b(1+y)$, and
$s_-/(1+y)^\lambda\le s(t,y)\le s_+$, with
$\sigma(t,y)=s(t,y)\sqrt y$. For $y>0$ the variance envelope is

$$
c_v \frac{\min(1,y^\gamma)}{(1+y)^{m_-}}
\le e^{-c_0(t)} v(t,y)
\le C_v(1+y^{m_v}+y^{-\omega}).
$$

The sections of $s,\log v,\rho$ are locally Lipschitz in the factor
under the time or time–price almost-everywhere quantifiers of their
coefficient record. Their factor derivative fields satisfy the bounds
$y|\partial_y(\cdot)|\le L(1+y^d)$. Correlation satisfies $|\rho|\le\rho_*$
with $\rho_*<1$. Strong realization also uses the uniform-on-compacts
price-Lipschitz bound for $\rho$. The threshold is
$\nu=2A/s_+^2>\max(1,\gamma+\omega)$. The general initial law requires
all positive $Y_0$ moments, all inverse moments of order below
$\nu$, strict factor positivity, and all absolute polynomial log-price
and positive exponential price moments.
[Positive coefficient and initial records](../LSV/PositiveFactor/Scaffold/PositiveContract.lean) ·
[Positive strong theorem](../LSV/StrongExistence/PositiveProfileStrongExistence.lean)

CIR Heston uses $v=y$ and the original Heston initial class. For its
strong corollary the price moment is $E[e^{X_0}]<\infty$, while the
positive factor has the positive integer and inverse moments in the
Heston statement. The proof specializes the positive construction
without replacing the selected physical law and its Sobolev range.
[Heston strong corollary](../LSV/StrongExistence/HestonStrongExistenceCorollary.lean) ·
[Heston weak conditions](HESTON_FORMAL_SCOPE.md)

## Periodic comparison classes

On $[0,T]\times\mathbb T_{L_x}\times\mathbb T_{L_y}$, the time tests are
products $\alpha(t)\psi(x,y)$ with smooth periodic $\psi$,
Lipschitz $C^1$ multiplier $\alpha$, and $\alpha(T)=0$.
The paired equation contains the integral of
$\alpha'\psi p$, each spatial flux paired with its derivative of
$\alpha\psi$, and the term $\alpha(0)\int\psi p_0$.
Their sum is zero. Narrow continuity identifies the relative
density traces and extends equality to all times.
[Weak periodic tests](../LSV/StrongExistence/PeriodicWeakClassicalTests.lean)

The regular comparison uses factor-only $v(t,y)$, zero correlation,
smooth periodic $a,\eta,b$ on the closed cylinder, and positive lower
bounds for $a,\eta$. The price coordinates share an initial smooth positive
periodic marginal and the joint density starts from common nonnegative
$p_0\in L^2$. Each density and weak spatial derivative lies in $L^2$.
For $q$ the common marginal, both satisfy
$\int (p_i/q)^2dy\le P^2$ for almost every $(t,x)$. The second
also satisfies $(\int|\partial_x p_2|^2dy)^{1/2}\le g(t)$ almost
everywhere with $g\in L^2(0,T)$. Require $1-\delta\le v\le1+\delta$
almost everywhere and strict positivity of

$$
\frac{1-\delta}{1+\delta}
-\frac{(1+\delta)\delta P\sqrt{L_y}}{(1-\delta)^2}.
$$

This compares two nonlinear fluxes with their own moments. Equality
of densities and of one-time laws follows. The stochastic path
comparison is an additional theorem.
[Regular comparison](../LSV/Periodic/CommonMarginal/Uniqueness.lean)

The entropy comparison uses a positive classical comparator with
continuous spatial jets on the compact cylinder and a smooth periodic
coefficient family. The price and variance have positive lower
bounds and the correlation bound is strictly below 1. The weak
solution carries $p\in L^2$ and both weak spatial derivatives of
$\sqrt p$ in $L^2$. Its conditional entropy bound uses the actual
marginal, the conditional moment of that density and the original
initial entropy term. The relative entropy estimate applies with the
same initial marginal. Equality of the initial joint densities gives
weak–strong uniqueness.
[Weak Fisher fields](../LSV/StrongExistence/WeakCalibratedEntropyMoments.lean) ·
[Entropy comparison](../LSV/Periodic/Entropy/WeakStrongUniqueness.lean)
