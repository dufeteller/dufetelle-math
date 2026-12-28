# Physical inverse moments at the critical first weight

[A logarithmic Euler energy](LOG_EULER.md) replaces the conditional inverse moment below by a logarithmic tail test.

This sharpens [the split price comparison](SPLIT_PRICE.md). Keep
all its assumptions, except replace the uniform conditional inverse
moment of $Y/B$ for the reference by
$$
 \mathop{\rm ess\,sup}_{t,x} E_2[Y^{-\alpha}\mid X_t=x]<\infty
 \quad\text{for some }\alpha>0 .
$$
The essential supremum uses the price law times time. The conclusion
is still equality of continuous path laws. This is an analytical
argument within the affine class. The signed test, scale and physical
moment bound remain additional conditions.

## Critical first energy

Take $k_1=1$ exactly throughout the first energy. Sectionwise
integration by parts is justified by finite inverse and second
moments a.e. from the unconditional hypotheses. Write $z=\log v$.
The signed square of [the correlation note](LOG_CORRELATION.md)
now gives
$$
 P/P_0=\|R_*\|^2+
 \left(l+(A-1)S/2\right)^2+
 [(1+A)^2-2A^2-\|K\|^2]S^2/4 .
$$
The bracket is at least $\delta(1+A)^2$. Thus this retains the
unit coefficient, controls $l,u,S$ and also controls $\|R_0\|$
by the triangle inequality. Here $A$ and $\|K\|$ are bounded by
the signed test. We make **no** inference of a bound on the full
lower $\|j\|_2$. In particular the stronger bulk estimate displayed
in the split note is not used at this endpoint.

The lower price flux bound is exactly the endpoint estimate in
[the moving interface proof](MOVING_PRICE_WEIGHT.md). For the upper
price remainder, $U_0(v)=u-\int_1^v d_0$ obeys
$|U_0(v)|^2\le2u^2+2\log(v)\int_1^\infty s d_0(s)^2ds$,
which only uses the upper part of $R_0$. Thus the decaying price
bound holds with exponent two.

In the mixed derivative formula the only undifferentiated lower
primitive has coefficient $k_1(k_1-1)=0$. The finite measure in the
second correction has mass $\int v\sqrt W\,dP_2\le 1+n$.
To see that $n$ stays bounded, if $n>2$, on $1<v<n/2$ the weighted
reference CDF is at most $v/n\le1/2$, so $\log(n/2)\le4(1-\delta)$.
The lower bound on $n$ is in the moving interface proof.
For $H=G(v)/v$ below one, $\int_{z<0}H=A$ and the positive measure
$v^{-1}dG$ has mass at most $1/n$. Consequently $H$ and
$K=H-\int_{-\infty}^z H$ have uniformly bounded variation there.
The jump at zero and the upper variation are bounded as well.
Hence the trace terms cost the same small derivative fraction plus
a multiple of $L_1$, using the global log trace estimate. No uniform
decay rate in the normalized left tail is required. This recovers
the first differential inequality of the split proof.

## Stronger energy in physical units

Set $k=1+\epsilon$ with $0<\epsilon<\alpha$, retaining the other
strict upper limits on $k$ from the split proof. Use $w_2=B^2y^{-2k}$.
For the reference tilted CDF,
$$
 B G(y/B)=n^{-1} E_2[Y1_{Y\le y}\mid X_t=x]
 \le C y\min(1,y^\alpha).
$$
It follows that
$$
 \int_0^\infty w_2 G(y/B)^2\,dy/y
 \le C\big[1/(2\alpha-2\epsilon)+1/(2\epsilon)\big].
$$
The same bound up to a constant holds after the Euler transform by
weighted convolution. Multiplication by $(M_1/a)(aq S/m)^2$
therefore costs at most $C P$. For the mixed correction the required
weighted variation before transformation is bounded by
$$
 C q B |M_1^{-1/2}-M_2^{-1/2}| E_2[Y^{-\epsilon}\mid X_t=x]
 \le C q\sqrt{B/m}|S| .
$$
Here $y^{-\epsilon}\le1+y^{-\alpha}$, and the denominator in the
square root difference includes $\sqrt n(\sqrt m+\sqrt n)\ge n$.
The weighted column estimate of [the Euler proof](EULER_BOUNDARY.md)
preserves this bound.

For the capped price error, when $m$ is bounded below, use
$h\le B/y$ and $B/M_1=1/m$ for both the primary and correction
terms. For small $m$, the annulus argument requires only
$P_2(v\le8m)\le1/4$. Indeed by monotonicity of the weighted CDF
and the signed test, for $0<s<1$,
$$
 P_2(v\le s)^2\log(1/s)\le(1+n)^2(1-\delta).
$$
This suffices uniformly. All powers of $B$ match as in the split
proof with $k_1=1$. The inverse transform still uses the strictly
positive shift $k-1$ in the second price reserve. The lower log
norm now gains $d^{2\epsilon}$ on $y<d$. The cutoff, initial trace
and absorption arguments therefore apply unchanged. This establishes
equality of one-time laws. The fixed-denominator weighted restarts
from the Euler proof use no conditional reference hypothesis and
give equality of path laws.

## Separation of the two conditions

At the level of conditional sections let $B=e^N$, $N\ge1$, and put
mass $1/(2\sqrt N)$ at $Y=1$ and the rest at $Y=B$. The signed
integral equals $1/4$, all physical inverse moments are at most
one, but every normalized inverse moment of positive order is
unbounded along this family. This illustrates the strict weakening
of the section condition only. It is not a construction of solutions.

The accompanying scalar lemmas in SplitPrice concern the endpoint
trace, the upper primitive and the annulus. The PDE proof remains
analytical.
