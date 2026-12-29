# Local absorption with the conditional Hellinger derivative

Under [cell comparison](HELLINGER_CELL_COMPARISON.md), assume the
conditional Hellinger distance $H$ is locally absolutely continuous
in price. Write $l=|x-x_0|$ and $q=q(t,x)$. For every $\epsilon>0$
there is $R>0$ such that at all sufficiently small times
$$
 t^{-2}\int_{l<R} q|m_1-m_2|^2
 \le \epsilon\int_{l<2R}q|H_x|^2+
 C_\epsilon t^{-1}\int_{l<2R}qH^2. \tag{1}
$$
This avoids differentiating $\sqrt q$. No fourth-power price term
remains on the right. The estimate is local, with radius depending
on the absorption tolerance.

## 1. Scalar price geometry

On either ray write $Q(l)$ for the outward probability. On a fixed
bounded interval $0\le l\le R_0$, for small times,
$$
 c(\sqrt t+l)/t\le q/Q\le C(\sqrt t+l)/t. \tag{2}
$$
The upper estimate follows from [upper hazard](SCALAR_UPPER_HAZARD.md).
For $l\le\sqrt t$ the lower estimate follows from the Gaussian lower
bound. Here are details for larger $l$, with constants uniform down
to $\sqrt t$. Work in outward coordinates, starting at zero, with
smooth spatial approximations as in the upper hazard proof. Take
the increasing cutoff there from $l$ to $l+\delta$, with
$\delta\le\sqrt t$, and use the whole time interval. Since the
drift is bounded, the perturbation identity there gives
$$
 (l/2)Q(l+\delta)\le E[f'(X_t) Z].
$$
For $p=1/t$ split $e^{L_s}\le e^K+e^{-(p-1)K}e^{pL_s}$.
The last exponential is bounded by $e^{C/t}$ times the stochastic
exponential of $p\sigma_x$ on $[s,t]$. Under this tilt the terminal
density is at most $C/t$ uniformly in $s$. Indeed the drift is
bounded by $C/t$ and one needs only the last $c t^2$ of evolution.
For detail, with drift bound $B$, variance uniformly Lipschitz and
elliptic, let $S(v)=\sup_y E[g_\delta(X_v-y)]$ for Gaussian kernels
of variance $\delta$ from an arbitrary initial law. Itô testing
against the backward Gaussian of variance
$\delta+\int_u^v a(w,y)\,dw$ gives
$$
 S(v)\le C/\sqrt v+C(1+B)\int_0^v(v-u)^{-1/2}S(u)\,du .
$$
The Lipschitz error supplies one power of distance against the second
derivative, and wider Gaussian kernels are controlled by convolution.
Taking the supremum of $\sqrt v S(v)$ absorbs the integral on the
stated short interval. Let the smoothing variance tend to zero.
Thus the large exponential contributes at most
$C\exp((C-K/2)/t)$ after integration in $s$. Choose $K$ so this
is absorbed by half the left side, using the scalar Gaussian lower
bound and $l\ge\sqrt t$. The remaining term is at most
$C_K t E[f'(X_t)]$. Pass to the original coefficients at fixed
cutoff and then to Lebesgue points. This proves (2).

In particular $q$ is comparable to a constant on any interval
of length at most $t/(\sqrt t+l)$ starting outwards at $l$, by
integrating the log derivative of $Q$ and applying (2) twice.
Also for any $b\le R_0$,
$$
 \int_0^b q l^2 H^2\le C t\int_0^b q H^2+
 C t^2\int_0^b q|H_x|^2. \tag{3}
$$
Integrate $-Q' l^2 H^2$ by parts, discarding the nonpositive
boundary contribution at $b$, and use $Ql\le Ct q$ followed by
Young's inequality. Both constants are independent of $b$.

## 2. Transfer of the cell excess

Starting at zero partition each ray by successive intervals of
length $d=t/(\sqrt t+l)$ at their left endpoint $l$, stopping
after covering $[0,R]$. The union on a ray is $[0,b]$ with
$b\le2R$ for $t$ small. Choose $2R$ inside the cell theorem range.
Each interval lies in a cell of length $2\sqrt t$ centered at its
left endpoint. The decomposition in section 1 of the linked cell
comparison thus gives
$$
 |m_1-m_2|^2\le C H^2(l_x^4+t+W),\qquad \int_{\rm interval}W
 \le Ct^{3/2},
$$
where $l_x=|x-x_0|$ and $W\ge0$. Use comparability from (2) and
the interval supremum estimate for $H^2$. The contribution of
$W$ before dividing by $t^2$ is at most
$$
 C\frac{t^{3/2}}d\int qH^2+
 Ct^{3/2}\left(\int qH^2\int q|H_x|^2\right)^{1/2}
$$
on this interval. Since $t^{3/2}/d=t+\sqrt t\,l$, for any
$\gamma>0$ summation and Young's inequality bound this by
$$
 C_\gamma t\int qH^2+\gamma\int q l_x^2 H^2+
 \gamma t^2\int q|H_x|^2
$$
on the union. Bound $l_x^4\le4R^2 l_x^2$ and apply (3).
Choose $\gamma$ and then $R$ small to obtain (1).

## 3. What enters the signed entropy dissipation

In the bounded elliptic regular setting of
[signed comparison](SIGNED_MIXED.md), write $P,R_f$ for the
conditional densities, $U=\partial_x\log(P/R_f)$ and
$S=\partial_x\log R_f$. Differentiation of the square roots and
the norm inequality give
$$
 |H_x|^2\le \tfrac12\int P U^2dy+
 \tfrac12\int(\sqrt P-\sqrt{R_f})^2 S^2dy .
$$
The first term is at most $C D^2$ by the centered derivative
calculation in signed comparison. Consequently (1) costs an
arbitrarily small multiple of the available dissipation plus
$C_\epsilon t^{-1}\int qH^2$ and a small multiple of the second
score integral weighted by $q$. If $|S|\le C/\sqrt t$ on the
enlarged price interval, the latter costs only $C t^{-1}\int qH^2$.
More generally an integrated bound of this order plus a fixed
multiple of the dissipation suffices. Neither bound is assumed
in (1) or deduced from the primitive hypotheses.

This result leaves remote prices, the conditional score contribution
and the other entropy production terms to control. It does not
prove uniqueness from a point trace. No Lean verification is claimed.

[Conditional transport](CONDITIONAL_TRANSPORT_COMPARISON.md) controls the Hellinger derivative and gives a separate global comparison criterion.
