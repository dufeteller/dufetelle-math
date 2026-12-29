# Spatially integrable score spikes via conditional Hellinger transport

Use [weighted entropy entrance](WEIGHTED_ENTROPY_ENTRANCE.md), with
either trace argument there or in [one-score entrance](ONE_SCORE_ENTROPY_TRACE.md).
Replace its exponential assumption on $W$ by the following alternative.

Assume a conditional transport for the reference law
$$
 \partial_x\pi_2+\partial_y(U\pi_2)=0,\qquad |U|\le C
$$
with the chain rule and integrations below justified on positive strips.
No smallness of the speed is needed. Suppose
$W\le W_0+W_1$ for nonnegative functions, and put
$A(t)=\sup_{n\in\mathbb Z}\int_n^{n+1}W_1(t,x)\,dx$.
Require $A\in L^2(0,T)$ and for some positive integrable $j$
$$
 \sup_t\int q\exp\{(W_0+A|\partial_x\log q|)/j(t)\}\,dx<\infty .
$$
Then path uniqueness still holds. This test can handle unbounded
integrable spatial singularities with no exponential moments.
It trades the original integrability requirement for a transport
assumption and a scalar price score test.

## 1. Differentiate a conditional distance

Let $h=\sqrt{\pi_1/\pi_2}$ and $H^2=\pi_2((h-1)^2)$.
The triangular discrimination in the parent note satisfies
$H^2\le d^2\le2H^2$, and $H^2\le2$. In its notation,
$$
 (\partial_x+U\partial_y)h=h(z+Uv)/2,\qquad
 \partial_x H^2=\pi_2((h-1)h(z+Uv)).
$$
Cauchy–Schwarz and ellipticity yield
$|\partial_x H^2|\le C H\sqrt{Z+F}$.
In particular the derivative contains no reference density score.
The transport assumption holds for translated conditional profiles
with uniformly bounded derivative of their translation.

## 2. Local one-dimensional Sobolev estimate

Set $f=q H^2$. On each unit interval the supremum of $f$ is at
most its integral plus the integral of $|f'|$. Summing yields
$$
 \int q W_1 d^2\le 2 A\int q\left[
 (1+|\partial_x\log q|)H^2+C H\sqrt{Z+F}\right].
$$
Young's inequality absorbs the last term into any prescribed
fraction of the parent dissipation, leaving $C_\epsilon A^2\int qH^2$.
Consequently the parent inequality holds with half its dissipation
and a new potential bounded by a constant times
$$
 W_0+A|\partial_x\log q|+A+A^2 .
$$
This has the required exponential estimate with time scale
a constant times $j+A+A^2$. The two trace proofs use only
integrability of the resulting right side and retained dissipation,
so they apply unchanged, followed by Osgood and linear restart.

## 3. The initial time cost

For a scalar Gaussian with constant variance rate $a$, the absolute
price score is distributed as $|G|/\sqrt{at}$ for standard normal
$G$. Thus the additional scalar price test is satisfied if
$A/\sqrt t$ is integrable, enlarging the time scale for $W_0$
by this amount and using Cauchy–Schwarz for the exponential.
For instance a potential component bounded by
$t^{-\beta}|x-x_*(t)|^{-\gamma}1_{|x-x_*(t)|<1}$ with
$0\le\beta<1/2$, $0<\gamma<1$ and arbitrary measurable center
passes the spike test. Such a potential itself has no positive
exponential moment against a Gaussian at any date. This compares
the analytic tests only, without asserting an LSV law realizes
that singularity. The transport and score estimates are not
deduced here from (H), (L), (C). No Lean certification is claimed.
