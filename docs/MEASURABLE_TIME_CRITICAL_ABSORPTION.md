# Critical absorption with measurable time coefficients

In [critical absorption](CRITICAL_SPIKE_ABSORPTION.md) assume
$|a_t-x_0|\le C\sqrt t$ for the spike center near zero.
Keep the inverse-density interval test, the critical power envelope,
convergence of $tW_1$ in price probability, and the ordinary trace and
strip inputs there. Replace the reference logarithmic Sobolev assumption
by the following two conditions.

1. For each $R<\infty$, $q_t(x_0+\sqrt t\,u)\ge c_R/\sqrt t$
on $|u|\le R$ for sufficiently small times.
2. The frozen reference drift $b$ and diffusion matrix $\sigma$
are bounded, measurable in time, spatially Lipschitz with bounded
Lipschitz constants on positive strips, and for all states $z,z'$
$$
 2(z-z')\cdot(b(t,z)-b(t,z'))+
 \|\sigma(t,z)-\sigma(t,z')\|_{HS}^2
 \le (\theta/t+k(t))|z-z'|^2,
$$
where $0\le\theta<1$ and $k\ge0$ is integrable.

The same nonlinear path uniqueness conclusion follows.
No time derivative or second spatial derivative of the frozen
covariance is used in this replacement.

## 1. Diffusive Poincaré by synchronous coupling

Let $Z$ denote the reference state, with deterministic start.
Write $K(t)=\theta/t+k(t)$ and $\sigma\sigma^\top\le\Lambda I$.
For a smooth compactly supported terminal test $g$ and $0<s<t$,
synchronous coupling and Itô give
$$
 E|Z_t^{s,z}-Z_t^{s,z'}|^2\le e^{\int_s^t K}|z-z'|^2 .
$$
For spatially smooth coefficients, the same bound on each
directional derivative in mean square gives
$$
 |\nabla P_{s,t}g|^2\le e^{\int_s^t K}P_{s,t}|\nabla g|^2
$$
by Cauchy–Schwarz applied in a unit direction before taking the
supremum. Integrating the backward martingale variance on $[u,t]$
therefore gives for deterministic start at $u>0$
$$
 P_{u,t}g^2-(P_{u,t}g)^2
 \le\Lambda\int_u^t e^{\int_s^t K}ds\ P_{u,t}|\nabla g|^2 .
$$

For precision, obtain the last inequality first with smooth space
and time coefficients on the fixed strip. Spatial convolution of
both coefficients with the same probability kernel preserves the
one-sided estimate by Jensen, and preserves the covariance upper
bound. Extend by zero in time outside the strip and mollify in
time, likewise convolving the zero extension of $K$. Smooth
approximations need no lower ellipticity for the variance calculation:
bounded smooth spatial derivatives give differentiable stochastic
flows by differentiating the SDE, and Itô applied to the backward
expectation gives the martingale formula. The smoothed costs converge
in strip $L^1$. Coefficients converge in integrated squared norm
locally uniformly in space by finite spatial nets and the uniform
strip Lipschitz bound. Synchronous stability by Itô and Grönwall
then gives terminal mean-square convergence (truncate the reference
state outside large balls using bounded coefficients). Pass to the
inequality for bounded continuous $g,g^2,|\nabla g|^2$.

Average the strip bound at $Z_u$ and apply total variance. The
remaining variance of $P_{u,t}g(Z_u)$ is bounded by
$\mathrm{Lip}(g)^2 e^{\int_u^t K}E|Z_u-Z_0|^2=O_t(u^{1-\theta})$
by the coupling and bounded coefficients. Sending $u$ to zero gives
$$
 \operatorname{Var}_{p_2(t)}g
 \le \frac{\Lambda e^{\|k\|_1}}{1-\theta}\,t\int|\nabla g|^2p_2(t).
$$
Cutoff and smooth approximation extend this to the smooth finite
energy ratio $h=\sqrt{p_1/p_2}-1$. As in the critical note,
$b_H=\int p_2 h^2\le 2\operatorname{Var}_{p_2}h\le C tD$.

## 2. Uniform small local mass replaces entropy concentration

Write $U_t(u)=tW_1(t,x_0+\sqrt t\,u)$ and
$z_t=(a_t-x_0)/\sqrt t$. On every fixed compact interval,
the scalar lower bound transfers convergence in price probability
to convergence in Lebesgue measure. The bound
$U_t\le K|u-z_t|^{-\gamma}$ gives uniform integrability there
by any power $1<p<1/\gamma$. Thus the local integrals tend to zero.
Since $z_t$ stays bounded, outside large compact intervals the
envelope is uniformly small. Consequently for each fixed $c>0$,
$$
 \sup_v\int_{v-c}^{v+c}U_t(u)du\longrightarrow0.
$$
In the [interval calculation](INVERSE_DENSITY_SPIKES.md) with
$r=c\sqrt t$ this says precisely $\sqrt t\,m(t)=o(1)$.
Before replacing the Hellinger mass by entropy that calculation
bounds the spike cost by
$C(m b_H/r+rm D)=o(1)D$. Absorb it, then use the original trace
and Osgood arguments. Positive strips use the earlier small-radius
interval test when the envelope and interval bounds persist there.

## 3. Application to the frozen calibrated coefficient

With bounded Lipschitz factor coefficients and a uniform ellipticity
gap, the triangular square root with first row
$(\sqrt v,0)$ and second row $(\rho s,\sqrt{1-\rho^2}s)$
uses $v=aV/n_2$. If $\mathrm{Lip}_{x,y} v\le C(1+t^{-\kappa})$
with $\kappa<1/2$, the drift and squared diffusion Lipschitz costs
are integrable, so one can take $\theta=0$. No temporal smoothness
of $a$ or $\rho$ is needed for this step. This still assumes a
spatial control of the actual conditional mean through $v$ and
does not establish the interval test or score estimates from
(H), (L), (C). Escaping spike centers require separate analysis.
No Lean verification is claimed.
