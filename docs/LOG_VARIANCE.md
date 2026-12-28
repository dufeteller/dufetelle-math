# A log-variance weight and the endpoint obstruction

[LogVariance.lean](../LSV/Calibration/Comparison/LogVariance.lean)
proves a pinned Wirtinger inequality, a bound for both oriented Volterra
operators and an obstruction for two endpoint tests. The change of
variable, averaging over thresholds and stochastic application in this
note are analytical arguments outside Lean.

## Criterion for a monotone profile

Use the real factor setting of [Weighted tails](WEIGHTED_TAILS.md).
After scaling away a positive function of time and price, take a fixed
smooth strictly increasing profile $V(y)$ with finite positive endpoint
values $a_0<a_1$. Put

$$
T=\log(a_1/a_0),\qquad t=\log(V(y)/a_0),\qquad
w(y)=\frac{V'(y)}{T V(y)}.
$$

Here $t$ is a spatial coordinate. Assume $w>0$ with bounded first two
logarithmic derivatives. For example $V(y)=a_0\exp(T/(1+e^{-y}))$
gives the logistic density as weight. In the decorrelated case the
criterion is now $T<\pi$, allowing a variance ratio below
$e^\pi\simeq23.14$. For the correlated case retain the bounds on $C$
from the weighted argument. One may use $L=T a_1$ and
$I=(1/a_0-1/a_1)/T$ in the mixed estimate there.

Let $D(y)$ be the difference of the two unnormalized factor tails at
a fixed base point and put $f(t)=V(y)D(y)$. The price tail flux after
removing the common positive prefactor is

$$
A_H f(t)= f(t)+\int_t^T f(s)\,ds-H(t)\int_0^T f(s)\,ds,
$$

where $H$ is the second tilted upper tail in the new coordinate.
The pairing and its comparison energy, up to $1/(T a_0)$, become

$$
\int_0^T e^{-t} f(t)A_H f(t)\,dt,\qquad
\int_0^T e^{-t} f(t)^2\,dt.
$$

The representation of $H$ as the expectation of $\mathbf1_{t<z}$
over a random threshold $z$ reduces the lower bound to each step.
Indeed $A_H$ depends affinely on $H$, and Fubini applies since the
sections here are bounded. For a step at $z$ the left interval has
operator $f-\int_0^t f$. On the right, reversing the coordinate by
$x=T-t$ gives the operator $f+\int_0^x f$ on the reversed input
and the weight $e^{-T}e^x$. The step at zero also covers the
fixed-denominator comparison after weighting by a past event.

## The checked inequalities

Take either orientation $s=\pm1$ on a segment of length $l\le T$.
For $1/2<k<\pi/(2T)$, define

$$
g(x)=e^{sx/2}\int_0^x f,\qquad u=g',\qquad v=-sg/2 .
$$

Then the weighted input and output are $u+v$ and $u-v$. The pinned
estimate $\int u^2\ge k^2\int g^2$ follows by integrating the square
of $g'-k\tan(k(l-x))g$. The barrier is finite on the closed interval
and the boundary terms vanish. Consequently

$$
\int_0^l e^{sx} f(x)\left(f(x)+s\int_0^x f\right)dx
\ge \frac{2k-1}{2k+1}\int_0^l e^{sx} f(x)^2\,dx.
$$

This is `oriented_volterra`. Taking the supremum over $k$ gives the
valid lower bound $(\pi-T)/(\pi+T)$ for both pieces and their average.
Thus the [weighted energy proof](WEIGHTED_TAILS.md) applies with
$1-\ell$ replaced by this number. In particular a sufficient condition
with correlation is $K^2<(\pi-T)/(\pi+T)$ using the same $K$ there.
The multiplier and cross coefficient obey the weighted derivative
conditions of that proof. The argument for the path law uses the same
bound with the step at zero.

## Time and price dependence

The same argument permits

$$
V(s,x,y)=c(s,x)\exp(\theta(s,x)F(y)),\qquad
0\le\theta(s,x)\le T_*<\pi,
$$

where $c>0$ cancels and $F$ is the distribution function of a fixed
smooth positive density $w$ as above. Indeed the coordinate length on
each section is $\theta$, and the normalized logarithmic slope on every
nonconstant section is exactly $w$. When $\theta=0$ the price tail flux
is simply $aD$. The lower bound $(\pi-T_*)/(\pi+T_*)$ is uniform.
No derivatives of $\theta$ are used in this argument. For the mixed
estimate after scaling use $L=T_* e^{T_*}$ and $I=1$.
This permits measurable variation of the contrast without differentiating
a time-dependent energy weight. All other assumptions of the weighted
tail proof remain in force.

## What fails at the endpoint

At $T=\pi$ define

$$
f_L=e^{t/2}(\sin(t/2)+\cos(t/2)),\qquad
f_R=e^{t/2}(\sin(t/2)-\cos(t/2)).
$$

The operator for $H=1$ sends $f_L$ to $-f_R$, while that for $H=0$
sends $f_R$ to $f_L$. The two diagonal pairings sum to zero pointwise.
No common positive diagonal measure with finite, nonzero combined test
energy can give a strictly positive coercivity constant for both.
The checked statements are `critical_exchange` and `critical_obstruction`.
The obstruction persists for larger lengths on the unrestricted test
space by extending both inputs by zero past $\pi$ for absolutely
continuous weights positive on the critical interval.

The tests concern a uniform estimate on arbitrary inputs for two
extreme reference operators. The extreme references and test inputs
need not arise together from a calibrated process. This does not show
nonuniqueness, or rule out a measure-dependent or nonlocal energy.
