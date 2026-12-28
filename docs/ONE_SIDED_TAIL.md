# One-sided comparison by clipping the energy weight

**Scope correction.** The [price moment obstruction](MOMENT_OBSTRUCTION.md) rules out this concentration hypothesis for autonomous full-support positive factors with independent noises and multiplier $V=y$, including the usual CIR case.

This strengthens [the power-tail comparison](POWER_TAIL.md) in two
directions. Keep the same autonomous positive factor, independent noises,
point initial price, scalar marginal bound, (H), multiplier proportional
to $y$, and boundary sign with $p>1$. **Drop the separate uniform inverse
moment hypothesis** $\sup_t\mathbb E[Y_t^{-s}]<\infty$.
Use the finite space-time measure $d\lambda=e^x q_t(x)^2\,dt\,dx$.

* If both laws satisfy the conditional concentration bound in that note,
  they still agree in path law.
* Alternatively impose the same concentration bound only on law 2.
  For law 1 assume the following integral is finite, writing $P_1$ for
  its conditional probability given price and $M_1=\int y\,dP_1$.

$$
\int \left[\int y^{-p}\,dP_1+
     (1+1/M_1)\int y^{p+1}\,dP_1\right]\,d\lambda <\infty .
$$

Then the two path laws agree. These alternatives need not imply each
other. In the second one neither a uniform conditional bound on law 1
nor a prescribed upper or lower bound on $M_1$ is assumed.
The integrated condition and concentration of the reference law have
not been derived from (H), (L), (C).

[OneSidedTail.lean](../LSV/Calibration/Comparison/OneSidedTail.lean)
checks the sign and probability inequalities, the lower clipped potential,
and the limiting argument on a finite measure space given convergence
and an integrable lower bound. The PDE estimates are analytical.

## The cross terms suffice

Normalize by the price mass. Write $T_i(y)=P_i((y,\infty))$, $H_i$ for
the mean-tilted upper tail, $A_i=1-T_i$ and $F_i=1-H_i$. Put
$w(y)=\max(y^{-2p},y^{2p})$ and

$$
G(y)=(T_1-T_2)(H_1-H_2)=(A_1-A_2)(F_1-F_2).
$$

For the reference law the power-tail proof gives two-sided bounds on
$M_2$, and the weighted square estimates for its deviations from the
step at one. Monotonicity and integration on $[y,2y]$ near zero and
$[y/2,y]$ near infinity give
$F_2\le C y^p$ below one and $H_2\le C y^{-p}$ above one (enlarge the
constant near one). The lower-tail inversion and upper-tail bound give
$A_2\le C y^{p-1}$ below one and $T_2\le C y^{-p-1}$ above one.

For the competitor, tilting up by the factor reduces the lower
probability, $F_1\le A_1$. This follows by splitting its first moment
at $y$. Below one the negative part of $G$ is at most
$A_1 F_2+A_2 F_1\le C y^{p-1}A_1$. Above one it is at most
$T_1H_2+T_2H_1$. Thus, writing $G^-=\max(-G,0)$,

$$
\int w G^-\,dy\le C\left(
\int_0^1 y^{-p-1}A_1\,dy+
\int_1^\infty (y^p T_1+y^{p-1}H_1)\,dy\right).
$$

By Tonelli the terms on the right are bounded respectively by
$\int y^{-p}dP_1/p$, $\int y^{p+1}dP_1/(p+1)$ and
$\int y^{p+1}dP_1/(p M_1)$. This is an integrable lower bound for
the pairing after any weight reduction. No square of a conditional
moment is required.

For almost every section the full pairing is finite. Indeed for law 1
the same moments imply $A_1\le C_{t,x} y^p$ and
$F_1\le y A_1/M_1$ below one. At infinity
$T_1\le C_{t,x} y^{-p-1}$ and $H_1\le C_{t,x} y^{-p}$.
To avoid a logarithmic endpoint loss, bound just one copy in each square
by these pointwise estimates and integrate the other using the three
Tonelli bounds above. This gives
$\int wy(T_1-1_{y<1})^2+\int(w/y)(H_1-1_{y<1})^2<\infty$.
The corresponding bounds for law 2 are in the power-tail proof.
Consequently the section coercivity argument there applies with $H_2$
alone, giving

$$
a\int w G\,dy\ge \frac{a}{M_1}(1-1/p-r)
\int wy(T_1-T_2)^2\,dy\ge0.
$$

In the two-concentrated-laws alternative the same conclusion holds
directly and $\int w|G|$ is uniformly bounded by Cauchy-Schwarz, so
the integrated competitor assumption is unnecessary.

## A bounded test at zero with no derivative loss

For integers $n\ge2$ replace $w$ by the continuous weight $w_n$ equal
to $w$ on $[1/n,n]$, constant $n^{2p}$ below $1/n$, and
$n^{2p+2}/y^2$ above $n$. On the negative half-line extend it by
$n^{2p}e^y$. For each $n$ this is a positive integrable locally Lipschitz
weight satisfying the decay and logarithmic derivative conditions of
[boundary diffusion](BOUNDARY_DIFFUSION.md) with constants depending on
$n$. No smoothness at the joins is necessary as the test uses only first
weak derivatives. On the positive line $0<w_n\le w$ and $w_n\to w$.

Use the whole-line tail equation with $u=e^{x/2}q_t(T_1-T_2)$,
$j=e^{x/2}a q_t(H_1-H_2)$ and $v=(\partial_x+1/2)^{-1}u$.
All three vanish below zero by equal masses. Although the multiplier
is unbounded, the two tails in each difference are probabilities and
the normalized price flux has mass $a q_t$, which supplies exactly the
integrability used in deriving and testing the weak equation for fixed $n$.

The crucial estimate is uniform in $n$. Write $l_n=(\sqrt{w_n})'/\sqrt{w_n}$.
Then $d l_n^2+2b l_n+b_y\le C_*$ almost everywhere for a single constant.
Below one $l_n$ is either zero or $-p/y$, so the assertion follows from
$p d-2yb\le C y^2$. Above one $l_n$ is $p/y$ or $-1/y$, where linear
growth suffices. Use constant continuation of $b,d$ to the left.

To justify the estimate at the degenerate end, smooth in the factor
first as in the measure commutator proof. With $g=(v_\epsilon)_y$ and
$h_\epsilon=\sqrt{w_n}v_\epsilon$, the exact principal diffusion term
is $-d|\partial_y h_\epsilon|^2+d l_n^2 h_\epsilon^2$ in unweighted
integration. The drift contributes $(b_y+2b l_n)h_\epsilon^2$ after
integration by parts. For any fixed $0<\theta<1/2$ apply the boundary
loss estimate to the diffusion commutator divided by $2\theta$, with
enlarged Lipschitz constant. The error costs at most
$\theta\int w_n d g^2+o(1)$ as $\epsilon\to0$ for fixed $n,\theta$.
The term with $w_n'$ and the drift error vanish for fixed $n$.
Since $w_n g^2\le 2|\partial_y h_\epsilon|^2+2l_n^2 h_\epsilon^2$,
absorb the derivative term and discard the remainder of the dissipation.
First send $\epsilon$ to zero and then $\theta$ to zero for fixed $n$,
using $\sup d l_n^2<\infty$ for that $n$. This order prevents a spurious
uniform loss near zero. Spatial cutoffs are removed for fixed smoothing
as in the whole-line argument.

Test also with the time factor $e^{-C_*t}$. The initial difference is
zero and the terminal energy is nonnegative. Taking the terminal date
up to the horizon through good dates yields

$$
\int f_n\,d\lambda\le0,\qquad
f_n(t,x)=e^{-C_*t}a(t,x)\int w_n G\,dy .
$$

For fixed $n$ these functions are integrable since $w_n$ is integrable.
Sectionwise dominated convergence gives a nonnegative limit $f$ by
coercivity. The cross-term estimate supplies a common integrable lower
bound. Apply dominated convergence to $\min(f_n,1)$ to conclude $f=0$
almost everywhere. This step does not presuppose integrability of the
positive part of the untruncated space-time pairing.

The joint laws now agree at almost every date by strict coercivity and
hence at every date by weak continuity. Their common denominator has
the bounded positive version furnished by law 2. Condition on the factor
noise as in the path-law argument of the power-tail note to obtain
equality of trajectories in law. The clipped test was used only for the
equal-mass comparison.
