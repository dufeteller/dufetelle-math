# Local transport proxies for conditional laws with unbounded centers

This removes the compact-range assumption from the
[factor resolvent comparison](FACTOR_RESOLVENT.md). Keep all of its
coefficient, scalar marginal and initial data hypotheses. Replace the
reference hypothesis by the following uniform control on nearby sections.
For some $1<r\le2$, for every $\eta>0$ there is $a>0$ such that any
two parameter points $z=(t,x),z'=(t',x')$ of $\mathcal N$ within
distance $a$ admit a coupling of $P_z,P_{z'}$ with
$\mathbb E|Y-Y'|^r\le\eta$. As before one can omit null sections.
In particular uniform continuity in $W_r$ suffices. No bounded range
of conditional means or uniform second moment over prices is required.
The conclusion is uniqueness of the calibrated path law.

[TransportProxy.lean](../LSV/Calibration/Comparison/TransportProxy.lean)
verifies the quadratic-over-linear mixture inequality, integration over
a coupling, retention under domination and the identity for normalized
densities. The kernel construction, PDE application and example below
are analytical.

## A translated positive approximation of the exponential kernel

Fix $l\ge1$ as in the factor resolvent proof. Put
$k(u)=l e^{-lu}1_{u\ge0}$. For any $\delta>0$ there is a strictly
positive probability density $g$ with Lipschitz logarithm, satisfying
$g(u)\ge e^{-la}g(u-a)$ for $a\ge0$, such that

$$
\int_{\mathbb R}\frac{k(y-v)^2}{g(y-v')}\,dy
\le 1+\delta+C_{\delta,l,r}|v-v'|^r .
$$

Indeed form the probability density
$g_0=(k(u)+l e^{Lu}1_{u<0})/(1+l/L)$ with $L$ large and mix it with
a small positive fraction of the probability density proportional to
$(1+u^2)^{-r/2}$. Both summands have logarithmic derivative at least
$-l$ almost everywhere, since $r/2\le1$. Their logarithms are Lipschitz,
as is the logarithm of their mixture. Choose the fraction small and
$L$ large so $g\ge k/(1+\delta/2)$. For sufficiently small displacement,
the log slope bound gives the desired estimate with right side $1+\delta$.
For larger displacement the polynomial component gives a bound
$C\int_0^\infty k(u)^2(1+|u|^r+|v-v'|^r)\,du$.
Absorb the constant into the displacement power away from zero.
The use of an integrable polynomial component is why this argument
requires $r>1$.

For a coupling $\pi$ of $P,Q$, write $h_P=k*P$ and $s_Q=g*Q$.
Cauchy-Schwarz in the coupling, then Tonelli, gives

$$
\int h_P^2/s_Q
\le \iint\left(\int\frac{k(y-v)^2}{g(y-v')}\,dy\right)d\pi(v,v')
\le 1+\delta+C_{\delta,l,r}\int|v-v'|^r\,d\pi .
$$

This bound depends on relative displacement alone.

## A proxy on the entire price line

Given the desired precision $\epsilon>0$, take $\delta$ and a fraction
$0<\alpha<1$ so small that
$(1+2\delta)/(1-\alpha)^2\le1+\epsilon^2$.
Use the local coupling hypothesis at cost $\delta/C_{\delta,l,r}$
and denote the corresponding distance by $a$. Choose a maximal
$a/4$-separated family $z_i$ in $\mathcal N$. It covers that set by
balls of radius $a/4$ and is countable by separability. Empty sets
require only the fallback below. Use positive normalized weights

$$
\theta_i(z)=\frac{\exp(-L_0 |z-z_i|/a)}
{\sum_j\exp(-L_0 |z-z_j|/a)} .
$$

The sums converge everywhere by planar packing. The log slopes are
bounded by $2L_0/a$ uniformly in the index, by the triangle inequality.
For $z\in\mathcal N$ the total weight of centers at distance at least
$a$ is at most
$C\sum_{n\ge1}(n+1)^2\exp[-L_0(n-1/4)]$, since the denominator is at
least $\exp(-L_0/4)$ and the annulus $[na,(n+1)a)$ contains at most
$C(n+1)^2$ centers. Choose $L_0$ large enough to make this at most
$\alpha$.

Set
$s_z=(1-\alpha)\sum_i\theta_i(z)s_{P_{z_i}}+\alpha/(\pi(1+y^2))$,
where $\pi$ in this denominator is the circle constant. This is a
probability density. The common log slope bounds survive mixtures,
as does the one-sided shift inequality. Its reciprocal is bounded
by $\pi(1+y^2)/\alpha$ even if all nearby center laws are very far from
the origin. On $\mathcal N$ the proxy dominates $(1-\alpha)^2$ times
the normalized mixture over the nearby centers. Each such center has
$\int h_{P_z}^2/s_{P_{z_i}}\le1+2\delta$. Convexity of the reciprocal
gives the same bound for that normalized mixture, so

$$
\int (h_{P_z}-s_z)^2/s_z=\int h_{P_z}^2/s_z-1\le\epsilon^2 .
$$

This supplies exactly the proxy used in the factor resolvent proof.
Its one-sided shift constant is independent of the grid spacing and
of the log slopes. Consequently the order of choices there remains
valid. The proof identifies one-time joint laws first and then restarts
the linear difference equation on cylinder-weighted sublaws.

## A noncompact example with two point initial coordinates

Fix $0<|\beta|<1$, target one, factor variance one, constant correlation
$\beta$ and $X_0=Y_0=0$. Let $q_t$ be the density of $N(-t/2,t)$ and
$n_t$ the density of $N(0,(1-\beta^2)t)$. Write
$z=y-\beta(x+t/2)$ and $p=q_t(x)n_t(z)$.
This is the joint Brownian reference with covariance $\beta$.
To make the example nonlinear, choose a nonzero smooth odd compactly
supported function $f$ and $\psi(x)=e^{-x^2}$. Put

$$
F_t(z)=\int_{-\infty}^z n_t(v)f(v)\,dv,\qquad
\phi(t,x)=\lambda t^3\psi(x),\qquad V=1+\phi f(z),\qquad
c=\beta\sqrt V ,
$$

with nonzero $\lambda$ small enough for strict positivity on the fixed
horizon. Use factor drift

$$
b=\frac{(\partial_{xx}+\partial_x)[q_t(x)\phi(t,x)F_t(z)]}
{2p}+\frac{\partial_x[(c-\beta)p]}{p}.
$$

Price derivatives here hold $y$ fixed, including differentiation of $z$.
Oddness gives $M=1$. The difference of the price terms from the Brownian
forward equation is $(\partial_{xx}+\partial_x)(q_t\phi n_t f)/2$,
and the difference of the mixed terms is
$\partial_{xy}[(c-\beta)p]$. Both cancel against $-\partial_y(bp)$.

For regularity, $F_t$ is supported on the same bounded interval enclosing
the support of $f$. On that interval $|F_t|/n_t\le C t$ by oddness,
$|f(v)|\le C|v|$ and integration towards the nearer infinite end.
The ratios $F_t'/n_t=f$ and $F_t''/n_t=f'-z f/((1-\beta^2)t)$,
and their first spatial derivatives, are bounded by $C(1+t^{-1})$.
The derivative of $F_t/n_t$ is bounded as well. Price Gaussian log
derivatives cost at most one power of $t^{-1}$ per derivative with
polynomial price factors absorbed by $\psi$ and its derivatives.
Expanding the product shows $b$ and its first spatial derivatives are
uniformly bounded. The coefficients admit bounded Lipschitz spatial
versions at zero. Thus the fixed-denominator SDE is uniformly elliptic
and Lipschitz. Linear forward uniqueness, or superposition followed
by Lipschitz uniqueness, realizes $p$ and gives a calibrated reference.
The coefficient assumptions of the existence theorem hold with the
quadratic potential and rate function $1+y^2$.

At every positive date the multiplier varies in the factor for every
price. The conditional law is Gaussian with center $\beta(x+t/2)$
and standard deviation $\sqrt{(1-\beta^2)t}$. Coupling by the same
standard normal bounds its $W_2$ displacement by
$|\beta|(|x-x'|+|t-t'|/2)+\sqrt{1-\beta^2}|\sqrt t-\sqrt{t'}|$.
The range has unbounded means at each date, so it fails the previous
relative compactness assumption but satisfies the present criterion.
