# Conditional transport and comparison on the whole price line

There are two distinct uses of transport. The first removes a score
term from a local form. The second yields a conditional trajectory
uniqueness criterion using only first Wasserstein continuity for the
transport step, but retaining the separate entropy hypotheses.

## 1. Transporting both square roots by the reference velocity

Use [local absorption](LOCAL_HELLINGER_ABSORPTION.md) in its regular
bounded elliptic setting. At a fixed date let $P,R$ be the two
conditional densities. Suppose locally in price
$$
 R_x+\partial_y(vR)=0,\qquad |v|\le M
$$
uniformly at small times. Use smooth positive densities with the
strip integrations by parts of [signed comparison](SIGNED_MIXED.md).
Equivalently in the smooth quantile representation the reference
factor quantiles have price derivatives bounded by $M$, since
$v=-\partial_x(\int_{-\infty}^yR)/R$ with zero boundary flux.
No transport assumption on the competitor is needed.

Set $h=\sqrt{P/R}-1$, $H^2=\int R h^2$, and
$(U,Z)=\nabla_{x,y}\log(P/R)$. Then
$$
 (H^2)_x=2\int R h(h_x+v h_y)
        =\int \sqrt{PR}\,h(U+v Z).
$$
Indeed transport the reference integration measure in the first
equality. With a cutoff of radius $n$ the boundary error is at most
$CM H^2/n$. Cauchy-Schwarz, or differentiating
$\sqrt{H^2+\delta}$ first and passing to the limit, gives
$$
 |H_x|^2\le\tfrac14\int P(U+vZ)^2
 \le C(1+M^2)D^2 .
$$
Here $D$ is the centered dissipation of signed comparison.
Consequently for any $\gamma>0$ there is $a_*>0$ such that
$$
 t^{-2}\int_{|x-x_0|<a_*} q|m_1-m_2|^2
 \le \gamma\int q D^2+C_{\gamma,M}t^{-1}\int q H^2.
$$
This eliminates the conditional score in this particular absorption
step. It does not remove other terms in the entropy identity.

## 2. A global conditional uniqueness criterion

Use the hypotheses of [averaged variance](AVERAGED_VARIANCE.md)
for a joint point start on the plane, **deleting its variance
condition**. In particular retain the bounded uniformly elliptic
setting, strip regularity and fixed-coefficient comparison,
the reference logarithmic score moment hypothesis and the trace
and density inputs of [two growth estimates](TWO_GROWTH.md).
Keep the full target (H). Assume the ordering and regularity of
[conditional selection](CHART_FREE_CONDITIONAL_SELECTION.md),
in particular $V=\Phi(t,x,F(x,y))$ with $\Phi$ nondecreasing in
its last argument. Spatial profiles independent of time are allowed.

Let $\nu_{t,x}$ be the law of $V(t,x,Y)$ under the reference
conditional section $R(t,x)$. Suppose for some increasing
compactifying coordinate $j:\mathbb R\to(-1,1)$, a homeomorphism
onto its range $(-1,1)$, one has
$$
 W_1(\nu_{t,x},\nu_{t,x'})\le L(t)|j(x)-j(x')|^\alpha,
 \qquad 0<\alpha\le1,
$$
where $L$ is bounded in measure on shrinking time slabs, meaning
$$
 \lim_{K\to\infty}\limsup_{T\downarrow0}
 \frac1T|\{t\in[T/2,T]:L(t)>K\}|=0 .
$$
Use continuous versions or the inequality for almost every pair.
Then the one-time joint laws agree at every date and the trajectory
laws agree. The criterion requires no small contrast. It uses no
bounded velocity from section 1.

Indeed let $v(t,x)=\operatorname{Var}(\nu_{t,x})$. On a common
bounded multiplier interval $[0,B]$, first and second moments give
$|v(t,x)-v(t,x')|\le4B W_1(\nu_{t,x},\nu_{t,x'})$.
Fix $d>0$ and $K<\infty$. At a good date $L(t)\le K$, if the
essential supremum of $v$ exceeds $2d$, then $v>d$ almost everywhere
on a compactified interval of length at least
$\delta=\min(1,(d/(4B(1+K)))^{1/\alpha})$.
Choose the center among points satisfying the pair inequality for
almost every other price. Even a one-sided interval next to an
endpoint meets $[-1+\delta/4,1-\delta/4]$ in length at least
$\delta/2$. Its inverse image there contains an interval of
ordinary length bounded below by a positive constant depending
only on $j,\delta$, by strict monotonicity and compactness.
Thus a fixed compact price interval carries an integral of $v$
bounded below by a positive constant at each such date.

The integrated conditional selection theorem on that fixed compact
implies that these dates occupy a vanishing fraction of $[T/2,T]$.
Send $K$ to infinity and then $d$ to zero. Boundedness gives
$$
 T^{-1}\int_{T/2}^T\operatorname*{ess\,sup}_{x}v(t,x)\,dt\to0 .
$$
Dyadic summation and Cesàro averaging imply the logarithmic
variance condition on both wings. Averaged variance now gives
entropy zero and equality of the one-time laws by continuity.
On positive strips the common moment determines the same
linear coefficients. The retained fixed-coefficient uniqueness
identifies the path restrictions there, and continuity at zero
gives the trajectory assertion.

## 3. Sufficient spatial tests and scope

For example take $j(x)=2\arctan(x)/\pi$. In the smooth setting
a sufficient condition with $\alpha=1$ is
$$
 \int R(t,x,y)|V_x(t,x,y)+v_{\rm tr}(t,x,y)V_y(t,x,y)|\,dy
 \le L(t)j'(x),
$$
where $v_{\rm tr}$ transports $R$ as in section 1 with integrable
flux and vanishing boundary terms. Test the transport equation
against smooth one-Lipschitz functions of $V$, integrate in price
and use Lipschitz approximation and Kantorovich duality. This
test concerns the rate of change of the multiplier along the
conditional transport, not the size of the velocity alone.

A second version only needs local spatial equicontinuity in
measure on each compact interval if
$\sup_{t\ {\rm small},\,|x|>A}\operatorname{osc}_y V(t,x,y)\to0$
as $A\to\infty$. The wings then have uniformly small variance
by the range bound, and the same interval argument applies on
each remaining compact. For instance
$V=2+e^{-x^2}\sin y$ has this range property and the ordering.
It still requires the regularity, transport continuity and score
inputs. No verification of those inputs for this example is claimed.

The compactified condition controls even prices escaping to infinity.
An ordinary uniform Lipschitz bound in unscaled price alone does not
supply that part of the proof. Neither this condition nor the entropy
regularity hypotheses have been derived from (H), (L), (C).
This is an analytical argument without Lean verification.

[Polynomial price windows](POLYNOMIAL_PRICE_WINDOWS.md) removes compactification under an additional scalar tail bound.
