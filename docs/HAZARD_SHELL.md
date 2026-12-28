# Two improvements of the reciprocal tail estimate

Use the single-law setting and outward coordinates of
[reciprocal tail](RECIPROCAL_TAIL.md). For either ray, fixed
$M>1$, $R\ge2$ and small $s$, write
$$
 I=\int_s^{2s}\int_R^{MR}D(t,x)\,dx\,dt,\qquad
 D=\operatorname{Var}(V\mid X)/n .
$$
Here $x$ is displacement from the initial price in the outward
direction. Constants may depend on $M$. The price assumption is (H).

* With the positive-strip regularity and joint reference score
  bound of [peak width](PEAK_WIDTH.md),
  $I\le C s^2(R^2+\sqrt s\,R^{7/2})$.
* Alternatively, if the locally absolutely continuous conditional
  mean has outward derivative $n_x\le K$ with $K\ge0$ on the
  enlarged shell $[R-1,MR+1]$ over the slab, then
  $I\le C s^2(R^2+s(1+K)R^3)$. This estimate needs no reference
  score bound. The constant is independent of $K$. A large
  negative derivative costs nothing.

Both use the same tested identity. In scaled time $\theta=t/s$,
let $r=sq/Q$ and use a smooth cutoff supported in the enlarged
shell, equal to one on the shell and with uniformly bounded first
two derivatives. Reciprocal tail gives, on this enlarged shell,
$$
 \int r\,dx\le CR^2,\quad \iint r^2\le CR^3,\quad
 s\iint r_x^2/(1+r)\le CR^3,\qquad r\ge c>0 .
$$
The first bound holds separately at each time. The only term
requiring improvement in the tested identity is
$s\iint\psi a r(2n+D)r_x$. The endpoint costs $O(R^2)$
and the other errors cost $O(sR^3)$ in scaled time.

## Direct upper bound on the hazard

Let $h(t)$ be the logarithm of the joint score integral and
$B=R+\sqrt{s h(t)}$. At a time of finite score take an interval
of length $\ell=s/B$ starting at the price in question. The
[reference lower bound](SCORE_LOWER.md) gives
$-\log\inf q\le C(1+h+R^2/s)$ on that interval. Jensen as in
peak width gives
$$
 \lambda t\fint |(\log q)_x|^2
 \le h+\log(B/s)-\log\inf q\le C B^2/s .
$$
Here $\log B\le B^2$ and $s$ is small. Cauchy-Schwarz therefore
bounds the oscillation of $\log q$ by a constant. Integrating on
the interval gives $Q\ge c\ell q$, hence $r\le CB$. In particular
this argument does not discard times of unusually large score.
Using the first spatial moment at each date,
$$
 \iint (1+r)^3\le CR^2\int_1^2(R^2+s h(s\theta))d\theta
 \le CR^4 .
$$
Thus $s\iint r|r_x|\le C\sqrt{s}R^{7/2}$ by weighted
Cauchy-Schwarz. The tested identity, positivity of the cubic
coefficient and conversion to physical time give the first bound.

## One-sided derivative alternative

Leave the sign of the mixed term intact. Its mean part satisfies
$$
 2s\int\psi a n r r_x=-s\int(\psi a n)_x r^2
 \ge -Cs(1+K)\int r^2 .
$$
For the variance part use
$$
 s r D |r_x|\le r^3 D/2+s^2 D r_x^2/(2r).
$$
Half the positive production remains. The last cost integrated
against $\psi a$ is at most $CsR^3$ since $r$ is bounded below.
The tested identity now gives the second bound.

## Applying the bounds only at possible crossing times

Retain the comparison and compact mean hypotheses of
[the shell barrier](SHELL_BARRIER.md), dropping its shell test.
Let $A$ be the unrestricted growth exponent of
[finite price moments](WING_MOMENTS.md). Choose $p>0$ with
$p(A-1)<2$. Only dyadic intervals ending at or before $R^{-p}$
need to be tested for each large shell. Indeed for
$R^{-p}\le t\le b$ the bound
$ty(t)\le C t^{1-A}(1+|\log t|)$ is uniformly $o(R^2)$ there.
Any crossing must therefore end earlier. Start the backward
dyadic partition at the actual crossing endpoint as before.

Suppose along arbitrarily large common radii on both rays every
peak of height above fixed $d>0$ on the shell forces $D>d/2$
on a subset of the shell of length at least $c_d s^\nu$ at
that time, for each fixed $d$ and $0\le\nu<1$. Require this only
for those early slabs. For example a uniform spatial Hölder
modulus on these shells suffices with $\nu=0$. The fraction of
peak times is at most $C_d I/s^{1+\nu}$. Consequently either
of the following suffices for the intermittent variance test:

1. $p(1-\nu)>2$ and $p(3/2-\nu)>7/2$.
2. On these enlarged shells $K\le C s^{-\gamma}$ with
   $\gamma\ge0$, $p(1-\nu)>2$ and $p(2-\nu-\gamma)>3$.

Indeed these inequalities make the fractions vanish uniformly
over the required slabs. Boundedness and then $d\downarrow0$
give vanishing averages of the supremum of the conditional
variance, since $n$ is bounded. The barrier and compact argument
yield equality at each date and on trajectory space. For example
with fixed peak width, case 1 allows $A<13/7$ and case 2 with
bounded upper derivative allows $A<2$. These are sufficient
conditions on estimates, not verified constants for specific
models. The score width of order $s/R$ alone is insufficient
for these tests. No claim under (H), (L), (C) alone is made.

Lean checks scalar estimates for the hazard, cubic integral,
mixed product and absorption. The PDE estimates and path
comparison remain analytical.

[Counting narrow peaks](NARROW_PEAK.md) replaces the width condition by a first mean gradient estimate and a growth exponent restriction.
