# A barrier for the scaled logarithm of entropy

## Conditional theorem

Keep the bounded model, matched finite initial levels, positive-strip
regularity and dyadic second moment of the reference log score integral
from [two growth estimates](TWO_GROWTH.md). Use the smooth multiplier
assumptions of [peak duration](PEAK_DURATION.md) and assume spatial
equicontinuity of the reference mean on every compact subinterval of
each open price ray for small times. Use the full price target (H).

Replace global small contrast by the following condition. With
$w=|x-x_0|$, for some sufficiently large fixed $M$ and sufficiently
small fixed $\delta>0$, there are arbitrarily large radii $R$ with
$$
 \sup_{0<t<b,\ R\le w\le MR}\operatorname{osc}_y V(t,x,y)\le\delta .
$$
Here $b>0$ is common to the radii. The thresholds depend only on the
uniform constants in the estimates below. There is no restriction
on the spacing of these radii. Then the original laws agree at each
date and on trajectory space.

For example, take $V=2+\chi(x)\tanh y$, with a smooth cutoff in
$[0,1]$ equal to zero on $[R_j,jR_j]$ in the outward coordinate,
and equal to one on $[2jR_j,3jR_j]$, for $j\ge2$ and
$R_{j+1}>4jR_j$, $R_2>2$. Fixed smooth transitions of width one
give uniform derivative bounds. This verifies the shell property
only. The score, regularity and compact mean hypotheses must still
be checked. In particular this is not a result for general (H,L,C).

## A local estimate independent of exponential smallness

Suppose entropy is positive somewhere. As in two growth estimates
we may shrink $b$ so $0<E<1$, $y=1+\log(1/E)\ge c/t$ on $(0,b]$.
Here $y$ denotes a scalar function of time, and the factor variable
in integrals below is denoted by $v$. Write $P=p/q$, $R_x=r/q$,
$F=\mathrm{KL}(P\Vert R_x)$ and
$g=qH^2=\int(\sqrt p-\sqrt r)^2\,dv$. Thus $\int g\le E$.
With $\mathcal D=\int qD^2$ the dissipation of
[the signed comparison](ORTHOGONAL_PRICE.md) (using the coercive
version in the signed mixed-flux argument), we have
$$
 -y'\le -c_0\mathcal D/E+C\int gK^2/E .
$$
All spatial integrals without a variable are in price. Use $J,L$
from two growth estimates, so $\int gJ\le CE(y+L)$.
Differentiating $g$ gives
$$
 g'_{x}=\int(\sqrt p-\sqrt r)\sqrt p\,\partial_x\log(p/r)\,dv
       +\int(\sqrt p-\sqrt r)^2\partial_x\log r\,dv .
$$
The first term costs $C\sqrt{E\mathcal D}$ in spatial $L^1$
by coercivity. The second costs at most
$C\sqrt{E\int gJ/t}$ by Cauchy-Schwarz, since the squared root
difference is at most $p+r$. Thus, with $B=\mathcal D/E$,
$$
 \|g\|_\infty/E\le C(\sqrt B+\sqrt{(y+L)/t}).
$$
This uses only the one-dimensional integrable derivative estimate.

Put $S=\sqrt t\nabla\log r$ and $A=\log R_x(e^{\lambda |S|^2})$.
By conditional entropy transfer and bounded contrast,
$K^2\le C(1+(A+F)/t)$. Also $\int gF\le2E$ since $g\le2q$.
For $I=\{w\le R\}$ the [reference lower bound](SCORE_LOWER.md)
integrated near one initial site gives
$q\ge c t^{-1/2}\exp(-C(1+h+R^2/t))$ on $I$.
Jensen with the subprobability $1_I g/E$ completed by a dummy
atom with $A=0$, and $\int q e^A=e^h$, gives
$$
 \int_I g A/E\le
 \log(1+\|g\|_\infty e^h/(E\inf_I q))
 \le C(1+h+R^2/t)+\log(1+\sqrt{tB}+\sqrt{y+L}) .
$$
The logarithm is at most $\epsilon tB+C_\epsilon+
\log(1+y)+L$. Choosing $\epsilon$ small absorbs the dissipation
cost. This replaces the linear dependence on $y$ in the interior
by a logarithm. No conditional pointwise score bound was used.

## A shell that cannot be crossed backwards

In the shell use $K^2\le C(1+\delta^2 J/t)$ from two growth
estimates pointwise. Outside $MR$ the price probability is at most
$\exp(-c_1 M^2R^2/t)$ by bounded characteristics for $R\ge1$
and small $b$. Whenever $c_1M^2R^2/t\ge 2y$, Jensen on that tail
and $g\le2q$ give $\int_{w>MR}gJ/E\le C(1+L)$, using
$e^{-2y}(2y+L)/E\le C(1+L)$.
Combining gives for $z=ty$
$$
 -t^2 y'\le C R^2+C\delta^2 z+
 Ct(1+h+L+\log(1+y)).
$$
Choose $D_0\ge4C$, $C\delta^2\le1/4$ and $c_1M^2\ge4D_0$.
On $D_0R^2\le z\le2D_0R^2$ the tail condition holds and
$z'\ge-C(1+h+L+\log(1+2D_0R^2/t))$.
The integral of this cost on $(0,b]$ is $O_b(1+\log R)$ by
dyadic summation. Choose a shell so large that this is below
$D_0R^2$ and $z(b)<D_0R^2$. If an earlier value reached
$2D_0R^2$, continuity gives a forward crossing from the upper
to the lower edge entirely within the band, contradicting the
integrated derivative bound. Hence $z$ is bounded near zero.

## Closing the argument

Fix a finite radius $R_*$ with $c_1R_*^2>2\sup z$. The same
outer estimate applies beyond it for all small times. On the
remaining compact price region the logarithmic average of the
supremum of the conditional variance vanishes. Indeed apply peak
duration on both compact rays outside any neighborhood of zero,
then use the central estimate of [averaged variance](AVERAGED_VARIANCE.md)
and shrink that neighborhood. Apply the fixed-tilt estimate there,
bounding the nonnegative entropy and exponential moment integrals
by their full-line values. The discarded exterior adds only
$C(1+L)/t$ to the upper bound for $-y'$. Its backward integral
is $O(1+|\log t|)$, so the same integrating factor proof yields
$ty\to0$, contradicting $ty\ge c$. Positive-strip fixed-mean
uniqueness and continuity at zero then give path equality.

Lean checks scalar score transfer, logarithmic absorption and
the two barrier inequalities. The spatial derivative estimate,
entropy argument and stochastic comparison are analytical.
