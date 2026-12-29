# Full correlation gap under conditional concentration

Use the bounded elliptic joint point setting and smooth entropy
identities of [automatic entrance](AUTOMATIC_ENTROPY_ENTRANCE.md).
Keep the joint central bounds or conditional Poincaré alternative
of [the joint trace](TRANSLATING_CONDITIONAL_SCORE.md).
No curvature lower bound or translating score assumption is used.
Fix any $r=\|\rho\|_\infty<1$. Write $w=V/\pi(V)$, $b=b_V$,
and introduce the weighted score
$$
 J^2=\pi\big((\partial_x w+(w-1)\partial_x\log\pi)^2\big),\qquad
 W=J^2+b^2(1+l^2+S^2+|\partial_x\log a|^2).
$$
On the interval considered assume $\int q\exp(W/j(t))dx\le M$
for some positive integrable $j$ and $b\le\epsilon$ uniformly
almost everywhere for a sufficiently small constant depending on
the coefficient bounds, contrast and $1-r$. Then path uniqueness
holds on that interval starting at zero. If the uniform dispersion
bound holds only near zero this yields only local uniqueness.

## Avoid estimating the two parts of the mean derivative separately

With $z=h_x$, $\pi(h)=0$ and $m=\pi((w-1)h)$, differentiation gives
$$
 |m_x|\le b\sqrt{\pi(z^2)}+J H,\qquad |m|\le bH .
$$
Thus large scores of a translating conditional law occur with a
centered weight. No smallness of the translation speed is needed.

Use the exact [price identity](SYMMETRIC_PRICE_CURVATURE.md) before
the signed curvature integration. The two terms $C u^2+C e u$
combine to $C m_x u$. Define local quantities
$$
 P=\frac{Q}{1-m^2}\mu\left(\frac{1+mh}{1-h^2}z^2\right),\qquad
 F=q\pi\left(\frac{s^2h_y^2}{1-h^2}\right).
$$
Here $P$ dominates $q\pi(z^2)$ up to a fixed constant. The leading
terms in $2E'$ at this price are $-P-F$ and the first mixed term
in the automatic entrance note. The latter costs at most
$2r\sqrt{PF}$ since
$$
 (A_0-B_0h)^2\le
 \frac{1-h}{2(1+m)}+\frac{1+h}{2(1-m)}
 =\frac{1+mh}{1-m^2}.
$$
This is Jensen with weights $(1\mp h)/2$. Thus at least
$(1-r)(P+F)$ remains before lower order terms.

The remaining price terms are bounded in absolute value by
$$
 Kq\sqrt{\pi(z^2)}\big(|m_x|+|m|(S+|l|)\big)
 \le K b P+K\sqrt{qP W}\,H .
$$
The remaining mixed terms similarly cost at most
$$
 K\sqrt{q F}\left(|m_x|+|m|(1+S+|l|+|\partial_x\log a|)\right)
 \le K b\sqrt{PF}+K\sqrt{q F W}\,H .
$$
These follow from conditional Cauchy–Schwarz, bounded contrast
and $|B_0|\le K|m|$. Choose $\epsilon$ small and apply Young to get
$$
 2E'+(1-r)\int(P+F)dx/2\le K_r\int q W H^2 dx .
$$
The right side is integrable by Jensen. The joint trace argument
therefore yields a sequence with vanishing entropy. The Osgood
estimate in the entrance note applies with this $W$, giving equality
at all dates, followed by the fixed-mean linear restart.

## Gaussian scale check

Suppose $a$ is constant and $\pi$ is Gaussian with mean
$d(t)+\gamma x$ and variance $\tau^2t$, $\tau>0$. Let $V$ have
bounded first spatial derivatives and positive lower and finite
upper bounds. Then $b^2=O(t)$ by Lipschitz continuity, and
$\partial_x w$ is bounded by differentiating the conditional mean
in translated coordinates. With $G$ the standardized factor,
$|w-1|\le K\sqrt t(1+|G|)$ and
$\partial_x\log\pi=\gamma G/(\tau\sqrt t)$.
Hence $J^2=O(1)$ by fourth moments and $S^2=O(1+t^{-1})$.
Since the price is scalar Gaussian, $t l^2$ has uniformly bounded
small exponential moments on finite horizons. This verifies the
averaged condition and small-time dispersion in this example for
any fixed finite translation speed. Conditional Poincaré gives the
trace input. These calculations do not establish Gaussian conditional
laws or these estimates for general LSV solutions. The weighted score
and uniform dispersion remain additional assumptions. No Lean
certification is claimed.
