# A variance budget along inward paths and excess levels

Use the autonomous setting of [forward variance lag](FORWARD_VARIANCE_LAG.md)
without any lag test. On a slab $[s,2s]$ choose either outward
coordinate and a threshold $l(t)\in[L/2,3L]$, $L\ge1$. Use $L=1$
with adjusted constants on compact rays away from zero.
Use $C$ for price excess, $Q$ for the tail, $g=Q/C$, $k=aq/(2C)$
and $b=C_t/C$. Suppose the threshold is absolutely continuous,
has total variation at most $K L$, and satisfies
$$
 l' g\le b
$$
along the curve. This includes every nonincreasing threshold and
curves following a constant excess level. The condition means that
the excess along the path is nondecreasing.

For any scalar tail exponent of [suffix control](SCALAR_SUFFIX_CONTROL.md),
the reference variance obeys
$$
 \frac1s\int_s^{2s} v(t,x_{l(t)})\,dt
 \le C_K s^{1-\kappa}L^{1-2\alpha}. \tag{1}
$$
In particular if an exponent at least $1/2$ is available, the bound
vanishes uniformly over all shells. For smaller exponents it vanishes
up to $L=s^{-M}$ whenever $M(1-2\alpha)<1-\kappa$.
This applies in particular to the variance loss at any forward lag
because its positive part is bounded by the starting variance.

## 1. Scalar cost along the path

At every date the scalar ordered transition ratio gives
$q(t,l+z)\le C_1 q(t,l)$ for $z\ge0$, as in
[displaced thresholds](DISPLACED_THRESHOLD.md). Split the tail at
distance $\sqrt{C/q}$ to obtain $Q\le C_2\sqrt{Cq}$, so $g^2\le C_3 k$.
The scalar excess identity gives $k/2\le b\le 2k$ at small times.
Writing $D$ for differentiation along the curve,
$$
 D\log C=b-l'g,\qquad
 \int_s^{2s} b\,dt\le C_4 L^2/s+\int_s^{2s}(l')_+g\,dt .
$$
For general positive speeds the last integral needs care. In fact
one can control $\int g$ directly without bounding $\int b$.
Put $r=b-l'g\ge0$. Then $g^2\le C_5(r+(l')_+g)$ implies
$g\le C_6(\sqrt r+(l')_+)$. The scalar Gaussian lower bound from
the initial point and the bounded first moment give
$\int r\le C_7 L^2/s$ by the endpoint log excesses.
Cauchy-Schwarz and the variation bound give $\int g\le C_K L$.

## 2. Cancel the motion in the excess means

Use $U=J/C$ for half the squared excess divided by the excess,
$N$ for the excess mean of $V$, $B$ for its tail mean, $n$ for
its threshold mean. From [the second excess budget](SECOND_EXCESS_BUDGET.md)
and [the excess flux identity](EXCESS_LEVEL_FLUX.md),
$$
 DU=J_t/C-l'-rU,\qquad
 DN=kv/n-r(N-n)+l'g(n-B)+O(1+g).
$$
Indeed $U_l=gU-1$ and $N_l=g(N-B)$. These chain rules along
curves follow directly by applying the payoff identities with
the moving strike. Equivalently mollify the strike in space
and pass by continuity of price and joint sections, using the
bounded strip coefficients and local positivity of $C$.
The spatial Lipschitz bound on $n$ gives
$|N-n|\le C_8 s^{-\kappa}U$ and
$g|n-B|\le C_8s^{-\kappa}$ by the two overshoot identities.

Since $|J_t|/C\le C_9(1+g)$, $U(s)\le C_{10}s$ and $U\ge0$,
integration gives $\int rU\le C_K L$. Using $r\ge0$ and bounded
$N,n$ in the second identity now yields
$$
 \int_s^{2s} kv\,dt\le C_K s^{-\kappa}L .
$$
The scalar power tail estimate gives $k\ge c L^{2\alpha}/s^2$
by integration outwards, proving (1).

## 3. What is still needed for uniqueness

If at each slab the fixed-height variance peaks on a polynomial
window are captured, up to dates of vanishing fraction, by $N_L$
such paths per dyadic shell (each with the same variation constant),
then the exceptional fraction is bounded by
$$
 o(1)+C_{K,d}s^{1-\kappa}\sum_L N_L L^{1-2\alpha}.
$$
This follows by Markov and a union bound and requires no peak width.
If the expression tends to zero on every fixed polynomial window
for each height $d>0$, polynomial localization and then strip
comparison give the two uniqueness conclusions. No such path
cover is proved here. Even uniform bounds for individual fixed
thresholds do not interchange a time integral and a price supremum.
This analytical estimate has not been verified in Lean.
