# An explicit tilt and tests at the left endpoint only

Use [normalized marginal entropy](NORMALIZED_MARGINAL_ENTROPY.md)
with its classical bounded elliptic hypotheses. In base units assume
also bounded $V_u$ and the global scaled price score bound
$|B(u,l)|\le K(1+|l+(x-x_0)/\sqrt t|)$ on $1/2\le u\le1$.
Use smooth profiles with the decay needed for the global integrations
below (e.g. Gaussian joint upper tails and polynomial log derivatives
on each positive strip, with no uniform constants in this decay).
Keep the parent notation $R,w,d,u_0$ and outer spatial averaging.
Write $D_0=\tau^{-\delta}/w$.

Here is a sufficient replacement for the parent profile tests.
On each outer interval choose a smooth probability density $p(l,z)$
such that
$$
 [H(f(u_0)\mid p)]\le Kd D_0,\qquad
 \left[\log\int p\exp(\epsilon|\nabla\log p|^2)dz\right]\le K D_0
 \tag{1}
$$
for fixed $\epsilon>0$. Both gradients are spatial. On the scalar side
assume
$$
 \overline{[(B(u,l)-B(u_0,l))^2]}\le K D_0. \tag{2}
$$
There are no other tests on the intermediate conditional densities.
This is an alternative criterion: the exponential score assumption
can be strong. The scalar test holds for deterministic time-only
targets since the Gaussian variance in base units stays bounded
away from zero and changes by $O(d)$, giving score change $O(Rd)$.

## 1. A bounded clock increment and an explicit density

Let $b=\log(q(u,l)/q(u_0,l))$. The local convolution $Q$ in
Section 2 of the parent note has $Q\asymp q$ and
$|\partial_u\log Q|\le K R^2$ throughout the rectangle.
As $dR^2\le1$, this gives $|b|\le K$ without a variation estimate.

First replace $p$ by $p_0=(1-d)p+d\gamma$ for the standard normal
factor density $\gamma$. This costs at most $-\log(1-d)\le2d$
in initial relative entropy. The exponential score test persists
after decreasing $\epsilon$ below $1/2$: use the posterior mixture
weights on the scores and convexity of the exponential of the
squared norm, then take logarithms. The Gaussian floor is used
only to control the outer cutoff.

At each point choose the unique real $\lambda$ solving
$$
 \log\int p_0(l,z)e^{\lambda V(u,l,z)}dz=b,\qquad
 h=p_0 e^{\lambda V-b}.
$$
The derivative in $\lambda$ lies between the fixed positive
bounds on $V$, so $|\lambda|\le K$ and $h\asymp p_0$.
Writing $n_h=\int Vh$, direct differentiation gives
$$
 \partial_u\log h-C(V/n_h-1)
 =\lambda(V_u-(V/n_h)\int hV_u),\quad C=q_u/q .
$$
Thus the inexact-reference cost is bounded. No derivative of
$C$ enters. In price,
$$
 n_h\lambda_l=B(u,l)-B(u_0,l)
 -\int h(\partial_l\log p_0+\lambda V_l).
$$
In the factor $\lambda$ is constant. Consequently, with
$J(l)=\log\int p_0\exp(\epsilon|\nabla\log p_0|^2)$,
$$
 \int(f+h)|\nabla\log h|^2
 \le K(1+|B(u)-B(u_0)|^2+J(l)+H(f\mid h)).
$$
Indeed Jensen bounds the score integral under $p_0$ by $J/\epsilon$,
and under $f$ the entropy variational inequality gives
$(J+H(f\mid p_0))/\epsilon$, with $H(f\mid p_0)\le H(f\mid h)+K$.
The last entropy on the right stays inside the cutoff energy and
is absorbed by Gronwall. The remaining terms meet the required
space-time test by (1)–(2).

## 2. Polynomial cutoff cost from the joint equation

We give details to avoid assuming a separate bound on outer
conditional entropies. Let $P=qf$ be the scaled joint density,
$\mathcal H=\int P\log P$, $\mathcal I=\int P|\nabla\log P|^2$,
integrated over both spatial variables. On the base strip
$$
 \mathcal H'+c\mathcal I\le K . \tag{3}
$$
Indeed write $X=\partial_l\log f$, $Y=\partial_z\log f$,
$\mu=\int vf X/a$, $Z=X-\mu$. The joint price flux derivative
is $vP(Z+B+O(1))$ and the mixed flux derivative in price is
$s\sqrt v P(Z+\mu/2+B+O(1))$. Pair with $X+B$ and $Y$
respectively in the entropy dissipation. The leading form is
the centered form of [rectangle entropy](CONDITIONAL_RECTANGLE_ENTROPY.md),
since $\int vf Z=0$. The term $\mu\int s\sqrt v fY$ costs
$K|\mu|$ by integration by parts. Remaining terms, including
the drift and factor coefficient derivatives, cost at most a
small multiple of conditional Fisher plus $K(1+B^2)$ per slice.
Now $\int q B^2\le K$ by the global score bound and the scaled
second moment of price about its starting point. Also
$\mathcal I=\int q(I+B^2)$, proving (3).

In dimension two Jensen and Gagliardo–Nirenberg give
$e^{\mathcal H}\le\int P^2\le K\mathcal I$ by applying the latter
to $\sqrt P$. Thus $(e^{-\mathcal H})'\ge c'-K e^{-\mathcal H}$
and $\mathcal H\le K$ for $u\ge3/4$, independently of the entropy
at $1/2$. Integrating (3) and using the Gaussian comparison lower
bound on joint entropy from the two scaled second moments gives
$\int_{3/4}^1\int P^2\le K$. All moment bounds here use deviations
from the starting point, so the constants do not grow with $R$.

On the outer interval $q\ge c e^{-KR^2}$: a fixed price interval
about the starting point has positive mass by the second moment,
then integrate the global score from a point of positive lower
density. Hence
$$
 \overline{[\int f^2]}\le K e^{KR^2}/(wd),\qquad
 \overline{[\int f e^{c z^2}]}\le K e^{KR^2}/w .
$$
The latter uses the bounded factor drift and diffusion from a
point via the exponential martingale tail estimate, for small $c$.
Because $h\ge c'd\gamma$, Jensen first inside each slice and then
over the rectangle gives
$$
 \overline{[H(f\mid h)]}\le K(1+R^2+|\log(wd)|).
$$
Indeed $\int f\log f\le\log\int f^2$ and
$c\int f z^2\le\log\int f e^{c z^2}$. This suffices for the
polynomial cutoff test. Apply the parent proof with the extra
bounded inexact-reference cost and the absorbed entropy term.
The shrinking Fisher bound follows, hence the parent one-date
conclusion and separately its path restart.

This construction does not prove (1) or (2) for existence laws.
Choosing $p=f(u_0)$ kills the first initial test but then the
second requires substantial regularity of that slice. Nor does
the calculation remove smoothness, positivity, the global scalar
score bound or the remaining parent restrictions. No Lean check
is claimed.
