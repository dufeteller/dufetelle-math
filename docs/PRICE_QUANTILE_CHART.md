# A price quantile chart at the full target regularity

Use the bounded elliptic joint setting, matched levels, mixed trace,
scaled density power and positive-strip inputs of
[Gaussian tilting](LOCAL_GAUSSIAN_TILT.md). Take the full (H).
There is no extra time regularity requirement on the scalar target.
We replace the moving diffusion chart by a spatial change of variables
at each date. The two density hypotheses below are additional.

Write $F_t$ for the scalar price distribution function, $q$ its
density, $\Phi$ and $g$ the standard normal distribution function
and density. Put
$$
 z=T_t(x)=\sqrt t\,\Phi^{-1}(F_t(x)),\qquad
 u=|x-x_0|/\sqrt t .
$$
Let $r$ be the reference joint density. Use the transformed joint
density $\tilde r(t,T_t(x),y)=r(t,x,y)/T_t'(x)$.

1. Assume the physical price slope satisfies
   $\sqrt t\,|(\log q)_x|\le C(1+u)$ near zero. Below we give
   a sufficient condition involving only supporting estimates on
   the original joint density. No such slope estimate is assumed
   for the transformed density.
2. In the transformed coordinates assume, separately for $j=z,y$,
   for almost every base point $w=(z,y)$ and all real $h$,
$$
 \log\tilde r(t,w+\sqrt t h e_j)
 \ge \log\tilde r(t,w)+\sqrt t h\,\partial_j\log\tilde r(t,w)
       -C(1+h^2)-\epsilon(t)z^2/t,
 \qquad \epsilon(t)\downarrow0\ \text{as }t\downarrow0 .
$$
   For example the separate lower bounds $-C/t$ on the second
   log derivatives in this chart suffice.

Then the one-time laws and the trajectory laws agree. In particular
we do not assume a rate of factor concentration, a sign of the
factor curvature, or injectivity of the bounded multiplier.

## The spatial derivative of the chart

Put $b=\min(F_t(x),1-F_t(x))$ and $v=|T_t(x)|/\sqrt t$.
The two scalar Gaussian bounds under (H) imply
$1+v\asymp 1+u$. Indeed both tails contain an interval of
length $\sqrt t$ adjoining the price, giving
$b\ge c\exp(-C(1+u)^2)$. The outward tail gives
$b\le C\exp(-cu^2)$. Compare with
$b=\Phi(-v)\asymp g(v)/(1+v)$.

On either adjacent interval of length $\sqrt t/(1+u)$ the
slope bound gives $q(t,\cdot)\ge c q(t,x)$ by integration.
Thus $b\ge c q(t,x)\sqrt t/(1+u)$ and
$$
 T_t'(x)=\sqrt t\,q(t,x)/g(v)\le C(1+u)/(1+v)\le C'.
$$
Only this upper bound is needed. In fact one may replace the
first hypothesis directly by the adjacent mass bound on $b$.

Here is a sufficient joint test for the first hypothesis. It
suffices to have the original price supporting estimate
$$
 \log r(t,x+\sqrt t h,y)\ge
 \log r(t,x,y)+\sqrt t h\,\partial_x\log r(t,x,y)-C(1+u)^2
$$
only at the two shifts $h=\pm(1+u)$. Integrate in the factor
and use Jensen under the reference section $R$. By normalization
$R(\partial_x\log r)=(\log q)_x$. The scalar Gaussian upper
and lower bounds give
$\sqrt t h(\log q)_x\le C'(1+u)^2$ at both shifts, as required.
In particular original separate lower price curvature suffices
for this step. We do not infer transformed curvature from it.

## Exact Gaussian cancellation

The transformed marginal is $g_t(z)=g(z/\sqrt t)/\sqrt t$.
The conditional section $\tilde R=\tilde r/g_t$ equals $R$
at corresponding prices. Integrate the second hypothesis over
the factor. For the price shift the exact marginal ratio is
$\exp(-hz/\sqrt t-h^2/2)$ and for a factor shift the integral
is unchanged. Since $\partial_z\log g_t=-z/t$, in both cases
$$
 \tilde R\big[\exp(h\sqrt t\,\partial_j\log\tilde R)\big]
 \le \exp\{C(1+h^2)+\epsilon(t)z^2/t\}.
$$
Integrate in $h$ against a centered normal of variance
$4\eta$ with $4\eta C<1$, then use Cauchy-Schwarz for the
two components. Returning to the original coordinates multiplies
only the price component by $T_t'$. For some fixed $\eta'>0$
we obtain
$$
 \log R[\exp(\eta't|\nabla_{x,y}\log R|^2)]
 \le C'+\epsilon(t)T_t(x)^2/t.
$$
This is the reference entropy form with zero Fisher cost and
$B$ equal to the right side divided by $\eta'$. For any fixed
large structural parameter $\lambda$, shorten the interval until
$\lambda\epsilon(t)/\eta'\le1/4$. The price integral of
$\exp(\lambda B)$ is bounded by
$\sqrt2\exp(\lambda C'/\eta')$ by exact normality. The comparison
of Gaussian tilting and the retained strip identification apply
in the original coordinates. No time derivative of $T_t$ or
transformed stochastic equation occurs anywhere.

The scalar mass bound and the transformed supporting condition
are not proved here from (H), (L), (C). This is an alternative
conditional result, not a verification for the six applications.
The proof is analytical and has not been checked by Lean.

[Scalar upper hazard](SCALAR_UPPER_HAZARD.md) removes the scalar mass assumption with bounded transformed defect.
