# Moving comparison profiles and measurable covariance changes

Retain the background assumptions of [time translations](TIME_TRANSLATION_PEAK.md)
including the joint point, full (H), bounded elliptic setting, spatial
bounds, global score, strip and trace inputs and the spatial bound on
$n=R[V]$. Drop (T) for $V$. Instead assume a bounded uniformly spatially
Lipschitz test $F(t,x,y)$ satisfying (T), with
$\operatorname{Lip}_x R[F]\le Ct^{-\kappa}$ on the same slabs.
Write
$$
 w=\operatorname{Var}_R F,\quad v=\operatorname{Var}_R V,\quad
 p=\operatorname{Cov}_R(F,V)/n .
$$
Assume $p\ge0$ and for each $d>0$ there is $c_d>0$ uniformly such that
$$
 v\ge d\Rightarrow w\ge c_d,\qquad w\ge d\Rightarrow p\ge c_d .
$$
Only the reference sections enter these conditions. No pointwise
ordering is required if these inequalities are verified directly.

Then the same variance conclusion holds for $2M(1-\alpha)<1-2\kappa$.
In particular under the retained nonzero entropy growth test
$P<1+(1-2\kappa)/(1-\alpha)$ one gets one-time equality and then
trajectory equality by the separate strip argument.

## Proof

Mollify $F$ in place of $V$ in the time translation proof. All maximal
estimates concern $F$ alone. With $f=R[F]$, the excess mean of the
mollified test now satisfies
$$
 |N-f|\le e+C s^{-\kappa}U,\qquad
 |N_t-kp|\le C(A+ks^{-\kappa}U+g).
$$
Indeed $R[FV]/n=f+p$ at the threshold. In particular the integrated
budget holds for $kp$, and the two endpoint estimates compare changes
of $f$ with integrals of $kp$. The calibrated covariance kernel still
uses $n$, which explains why both spatial bounds are retained.

Start with a peak of $w$. For the short Gaussian estimate freeze only
$F$ at the starting date. At each section replacing the frozen variance
by the current one costs at most
$4\|F\|_\infty\|F(u)-F(t)\|_\infty$ by expanding the second moment
and the square of the mean. The time average error tends to zero on
the short interval. Thus on a fixed fraction of its last half $w$
exceeds a fixed positive level, and so does $p$. The short transfer
of the linked proof gives an integral lower bound for $kp$ on each
displaced threshold. By the excess lower bound there this gives
$\int_t^{t+H^2}\int_I q p\ge c H^2 B q_0$.

For clarity $p$ need not be bounded by a constant times $w$.
Cauchy-Schwarz gives $p^2\le Cw$ by boundedness of $V$ and positivity
of its lower bound. Since the price mass of this rectangle is at most
$C H^2 Bq_0$, integral Cauchy-Schwarz gives the same lower bound
up to a constant for $\int_t^{t+H^2}\int_I qw$. Freeze $F$ again,
using the uniform scalar upper bound there, and select the terminal
date as in the time translation proof.

Backward persistence with constant centers chosen afterwards as
$f(u,l)$ now gives $\int_J\int_{I'}qw\ge c B^3 q_0$.
The price mass is at most $C B^3q_0$, so discarding $w<\eta$ for
small fixed $\eta$ retains half that lower bound. On the rest use
$p\ge c_\eta$ and bounded $w$. This gives the needed lower bound
for the integral of $qp$ and hence the fixed change of $f$.
The unchanged counting argument gives vanishing slab averages of
the window supremum of $w$. For any $d>0$ the supremum of $v$
is bounded by $d+\|V\|_\infty^2\sup w/c_d$, proving the claim.

## A multiplier outside the direct translation test

Take $F(t,x,y)=\cos(\pi\log_2 t)\tanh y$ and
$V=2+F+\beta(t)F^3$ for $t>0$, with
$\beta(t)=(1+\operatorname{sgn}(\sin(t^{-2})))/8$.
The test satisfies (T) with $\kappa=0$ since its time derivative
is bounded by $C/s$ on enlarged slabs and $|r|\le s^2$.
The increasing map has slopes between 1 and $7/4$ on $[-1,1]$,
so the two covariance tests follow from independent copies.
The order in $y$ reverses repeatedly.

In contrast take $s=2^{-j}$ and $r=\pi s^3/2$. On
$[s,1.02s]$ the absolute cosine exceeds $0.9$, and the phase
decrement $u^{-2}-(u+r)^{-2}$ lies between $0.9\pi$ and $1.1\pi$
for large $j$. On phases modulo $2\pi$ in $[\pi/4,3\pi/4]$
the sign flips. These phases occupy at least $cs$ in time since
the phase derivative has magnitude comparable to $s^{-3}$ there
and the interval contains order $s^{-2}$ full periods.
The change in $F$ is $O(s^2)$, so the spatial supremum change
in $V$ is bounded below by a positive constant on this set
(take $y$ large). The translation integral is at least $cs$,
violating (T) for all $\kappa<1/2$. This example checks the
multiplier conditions only, not the solution-dependent inputs.
The result is analytical and has not been checked in Lean.
