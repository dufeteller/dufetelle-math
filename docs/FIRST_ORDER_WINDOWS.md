# A first-order criterion on moving price intervals

Keep the bounded model, smooth multiplier, reference score, matched
finite initial levels and strip assumptions of the
[averaged variance argument](AVERAGED_VARIANCE.md) and (H).
On positive time strips require the reference mean to be locally
Lipschitz in time and price with polynomial bounds on its first
derivatives. No second derivative of the mean is used.

For each outward ray and each fixed $a_*>0$ define
$$
 E_x(t)=\sup_{z\ge a_*}(1+z)^3\int_z^{z+t}|n_x|^2\,dx,\qquad
 E_t(t)=\sup_{z\ge a_*}(1+z)\int_z^{z+t}(n_t)_+^2\,dx .
$$
Here $x$ is the outward coordinate and $n$ is the reference
conditional mean. These are measurable by restricting to rational
starting points and using continuity of sliding integrals.
A sufficient condition for equality of the one-time and path
laws, without a restriction on the entropy exponent, is
$$
 \int_s^{2s} E_x(t)\,dt+s^2\int_s^{2s}E_t(t)\,dt\to0 .
$$
This criterion permits localized upward changes. It imposes
spatial weights at infinity and is not deduced from (H), (L), (C).

## First derivatives only

Use the notation of [the outward test](OUTWARD_MEAN.md).
After one spatial integration by parts the identity becomes
$$
 (aqD)(z)=\int_z^\infty
 [2q\phi n_t+(aq-\phi(aq)_x)n_x-q(2G\phi'+f\phi)]\,dx .
$$
Indeed the derivative of the test in the curvature term cancels
the $\phi'$ part of the mean slope coefficient. The boundary
term vanishes since $\phi(z)=0$. To avoid assuming curvature,
test the price equation in divergence form, integrating its
diffusion term once against $(n\phi)_x$. In the term containing
$n\phi'$ integrate back onto that factor, retaining the jump
of $\phi'$ at the threshold. This gives the displayed expression
directly. Smooth compact approximations converge on positive
strips by local Lipschitz regularity and local integrability of
$(aq)_x$. For the cutoff limit, the reference score moment,
Cauchy-Schwarz and Gaussian price tails give integrability of
$|q_x|$ against exponential times polynomial weights on such
strips (the second score moment costs at most $h/(\lambda t)$).
Thus the identity holds for almost every time and threshold.

## Price estimates at good times

Take $h(t)\le1/t$ as in [peak width](PEAK_WIDTH.md), and put
$I_j=[z+jt,z+(j+1)t]$, $Z_j=1+z+jt$, $j\ge0$. Use $S=q_x/q$
and $Q_j=Q(z+jt)$. With structural constants and small $t$,
$$
 Q_j\le Ct q(z)e^{-cj},\qquad
 \sup_{I_j}q\le C Z_j Q_j/t,\qquad
 \int_{I_j}q S^2\le C Z_j^2 Q_j/t^2 .
$$
The first bound follows by integrating the Mills inequality,
the second by [the upper hazard estimate](HAZARD_SHELL.md).
For the third use Jensen on the entire price tail starting at
$z+jt$. Conditional Jensen gives $\int q e^{\lambda t S^2}\le e^h$.
The cost after normalization is $h+\log(1/Q_j)\le C Z_j^2/t$
by the scalar Brownian lower bound. This uses no lower bound
on the probability of the individual interval.

## Local estimates and averaging

On $I_j$, $\phi\le t(j+1)e^{(j+1)t}$ and
$\phi'\le e^{(j+1)t}$. Absorb these exponential and polynomial
factors into a slower decay $e^{-c'j}$ for small $t$.
For the time term Cauchy-Schwarz gives
$$
 \int_{I_j} q(n_t)_+
 \le (Q_j\sup_{I_j}q)^{1/2}(E_t/Z_j)^{1/2}
 \le C Q_j\sqrt{E_t/t}.
$$
The same argument for $|n_x|$ gives $C Q_j\sqrt{E_x/t}/Z_j$.
For the derivative of the density,
$$
 \int_{I_j}|q_x n_x|
 \le (\int_{I_j}q S^2)^{1/2}
       (\sup_{I_j}q\,E_x/Z_j^3)^{1/2}
 \le C Q_j\sqrt{E_x/t^3}.
$$
Since $a_x$ is bounded, summing and dividing by $a(z)q(z)$
now yields at good times
$$
 \operatorname*{ess\,sup}_{z\ge a_*} D(t,z)
 \le C(t+\sqrt{t E_x(t)}+\sqrt{t^3 E_t(t)}).
$$
Bad times in $[s,2s]$ have fraction $O(s^2)$ and $D$ is bounded.
Cauchy-Schwarz in time therefore bounds the slab average by
$C(s+s^2+(\int_s^{2s}E_x)^{1/2}+s(\int_s^{2s}E_t)^{1/2})$.
This proves the required log-average test by dyadic summation.
The central estimate and positive-strip identification of path
laws are those of averaged variance.

For example, the sufficient bounds
$|n_x|\le Ct^{-\gamma}(1+x)^{-3/2}$ and
$(n_t)_+\le Ct^{-\delta}(1+x)^{-1/2}$ work for
$\gamma<1,\ \delta<2$. The integral criterion itself uses only
the positive part of the time derivative and no pointwise
small-time derivative envelopes. These are conditions on a
reference solution, not model examples.

Lean checks the first-order cancellation and the scalar weight
arithmetic. The weak identity, score estimates and comparison
remain analytical.

[The finite-step criterion](SCALAR_FORECAST.md) uses increments and scalar price transitions instead of derivative envelopes.
