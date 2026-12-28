# Finite price moments and a moving cutoff in the reference variance test

[First moment balance](WING_BALANCE.md) derives this criterion from spatial slope estimates without time derivative bounds on conditional means.

## Statement

Take [averaged variance](AVERAGED_VARIANCE.md) without its wing
assumption. Keep the bounded real-factor setting, finite initial
support with matching levels, regularity, joint trace and reference
score assumptions. Use the same notation $v(t,x)=\operatorname{Var}_R V$
and $q=q(t,x)$. Fix $b_0<\min(1,T)$ small enough for the initial
level bound. Let $A$ be any finite coefficient in the unrestricted
linear growth bound below. Choose $p>A$ with $p>1$ and
$m>(p-1)/2$. Put $r(t)=t^{-p}$. It suffices that for every fixed
$a>0$ the quantity
$$
 V_a(t)=\left(\int_{a\le |x-x_0|\le t^{-m}}q(t,x)
                    v(t,x)^{r(t)}dx\right)^{1/r(t)}
$$
satisfy
$$
 \liminf_{s\downarrow0}\frac{\int_s^{b_0} V_a(t)\,dt/t}
                              {\log(b_0/s)}=0 .
$$
Then the original path laws coincide. The exponent is finite at
each positive time, but grows rapidly. This is not a fixed-order
moment criterion. One may instead use the simpler quantile test
at the end. No variance assumption is needed outside the moving
cutoff. The earlier uniform wing hypothesis implies this test.

## First use the unrestricted comparison

As in [two growth estimates](TWO_GROWTH.md), suppose the entropy
is nonzero somewhere. Its trace and the quadratic bound imply
$0<E<1$ and $y=1+\log(1/E)\ge c/t$ on $(0,b]$ for small $b$.
Using full bounded oscillation in the second estimate, with no
smallness, gives
$$
 -y'\le C+A(y+L)/t,\qquad A=C_3(\sup_{t,x}\operatorname{osc}_y V)^2 .
$$
Here $L\ge1$ has bounded dyadic averages and $C_3$ is the constant
in that estimate. This choice of $A$ does not use a variance test
or a lower bound for $E$. Integrating backwards gives
$$
 y(t)\le (b/t)^A\left[y(b)+Cb+A\int_t^b L(s)\,ds/s\right]
 \le C_b t^{-A}(1+\log(b/t)).
$$
In particular $y(t)/r(t)\to0$. This preliminary bound is used only
to select how high a price moment suffices.

## Trimming the variance

Let $U(t)=\|v(t,\cdot)\|_{L^{r(t)}(q\,dx)}$ on the whole line.
By the central estimate of averaged variance and bounded price
drift and variance,
$$
 U(t)\le C(t(1+h(t))+a^2)+V_a(t)
       +C\left(C e^{-c t^{-1-2m}}\right)^{1/r(t)} .
$$
The last term vanishes since $1+2m>p$. Thus the lower logarithmic
average of $U$ is at most $Ca^2$ for every $a>0$, hence zero.
This reasoning does not require the same sequence of times for
different radii. All norms are uniformly bounded by bounded contrast.

Set $G_t=\{x:v(t,x)\le e U(t)\}$. By Markov's inequality its
complement has price mass at most $e^{-r(t)}$, also when $U=0$
by direct inspection. The fixed-tilt proof of averaged variance
applies on $G_t$ with $eU(t)$ in place of the supremum. On the
remaining set use the original bound $K^2\le C(1+J/t)$ with
$H^2\le2$. The exponential moment $\int q e^J=e^{L-1}$ gives
$$
 \int_{G_t^c} qJ\le e^{-r(t)}(L+r(t)).
$$
Indeed the integral of the tail is bounded by the integral over
$z\ge0$ of $\min(e^{-r},e^{L-1-z})$. Since $E=e^{1-y}$ and
$y/r\to0$, after division by $E$ the exceptional contribution to
$-y'$ is bounded by $C e^{-r/2}(1+L+r)/t$ near zero. This is
integrable by the dyadic bound on $L$, without a pointwise upper
bound on $L$.

## Only a subsequence is necessary

Consequently, for each fixed tilt $u\ge1$,
$$
 -y'\le f(t)+ k(t)(y+B)/t,\qquad
 k(t)=C_*(u^{-1/2}+e^{u/2}\sqrt{eU(t)}),
$$
with $f\ge0$ integrable and $B\ge0$ of bounded dyadic averages
as in averaged variance. Take $C_*/\sqrt u<1/2$. By Cauchy-Schwarz
along a sequence realizing the lower logarithmic average of $U$,
there are $t_j\downarrow0$ with
$\int_{t_j}^b k(s)ds/s\le(3/4)\log(b/t_j)$.
The backward bound gives
$y(t_j)\le C(b/t_j)^{3/4}(1+\log(b/t_j))$, contradicting
$y(t_j)\ge c/t_j$. The same path identification follows.

## Quantile version

Equivalently for the purpose of sufficiency, skip the moment
calculation if there is any bounded measurable threshold $d(t)\ge0$
of zero lower logarithmic average with
$q\,dx\{v>d(t)\}\le e^{-t^{-p}}$ for small times. Use $d$ instead
of $eU$ in the trimming argument. This is a sufficient alternative,
not a claim that the two tests are equivalent at the same exponent.
For example bounded variance supported beyond the moving cutoff
costs nothing in the stated annular test. This is an illustration
of the test on scalar functions, not a constructed calibrated law.

The proof still needs information at very rare prices and gives
no derivation of either test from (H), (L), (C).
