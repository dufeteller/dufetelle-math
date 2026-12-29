# A Cesàro test on backward time scales

Assume (H). First one may divide the target by its value at a
fixed price and use that value as deterministic clock speed.
This removes any purely temporal positive bounded scalar modulation.
In what follows $a,t$ refer to the chosen clock, with uniform
ellipticity and spatial Lipschitz constants in that clock.

For $u_j=t2^{-j}$ let $m_j$ be the temporal average of $a$
on $[t-u_j,t]$, a function of price. Set
$$
 d_j(t)=\frac1{u_j}\int_{t-u_j}^t
 \|a(s,\cdot)-m_j\|_\infty\,ds .
$$
The supremum may be taken over rational prices. Suppose
$$
 \lim_{n\to\infty}\sup_{0<t<t_0}
 \frac1n\sum_{j=0}^{n-1}d_j(t)=0. \tag{1}
$$
Then the [reset coordinate conclusion](RESET_PRICE_COORDINATES.md)
holds: on both rays the scalar power estimate is valid for every
$0<\alpha<1$. In particular the half-power comparison gives
one-time and trajectory uniqueness under its remaining joint
hypotheses. No finite bound on the number of temporal switches
per slab is needed.

## 1. A coordinate for each duration octave

Use the common conditioned control of reset coordinates. Fix
$\alpha<1$, $\alpha>0$, $u_0^*=t l^{-\alpha}$ and take the
indices whose duration ranges $(u_j/2,u_j]$ meet $[u_0^*,t]$.
There are $n\le 2+\alpha\log_2 l$ such indices. For each use
the coordinate with derivative $m_j^{-1/2}$, so the drift is
uniformly bounded and the controlled coefficient is
$\sigma_j=\sqrt{a/m_j}$. The simultaneous martingale event still
has conditional probability at least one half with a fixed
constant in $C\sqrt{uJ}$, $J=1+\log(2+l^2/t)$. Indeed use the
price martingale maximal estimate once per coordinate on its own
terminal interval of length $u_j$ and on the original price for
all lengths. The sum of the exceptional probabilities is at most
$C n e^{-c K^2 J}$ for a chosen maximal constant $K$.
The energy martingale and initial clock estimates are unchanged.

For any duration $u$ in the indicated octave the integrated
absolute variance discrepancy from one on that suffix is at most
$Cud_j(t)$, uniformly over paths. The unconditioned Brownian
clock is therefore at least $u\max(c_0,1-Cd_j)$ for a structural
$c_0>0$, and is at most $C u$. Its normalized lower bound has
inverse square root at most $1+C'd_j$. The lower transition
probability proof of reset coordinates gives
$$
 \sqrt{uH(u)}\le (1+C'd_j)
 [z_j(l)-z_j(X_{t-u})]_++C\sqrt{uJ}.
$$
The positive part is bounded by
$V(u)+C\sqrt{u d_j H(u)}+C\sqrt{uJ}$, since
$\int_{t-u}^t|\sigma_j-1|^2\,ds\le Cud_j$ along any path.
Use the original-coordinate global estimate
$\sqrt{uH}\le C V+C\sqrt{uJ}$ in the middle term. Thus on
$\delta=\sqrt{uJ}/V\le1$,
$$
 1\le E=uH/V^2\le1+C\sqrt{d_j}+C\delta .
$$
This uses only time averages of the coefficient discrepancy.

## 2. The accumulated error may grow

Choose $1<\beta<1/\alpha$ and $\eta>0$ with
$\eta+\alpha\beta<1$. Let $R_0>1$ correspond to $\beta$ in the
tangent inequality of reset coordinates. Bootstrap
$$
 V(u)\ge b l^{1-\eta}(u/t)^\beta
$$
backwards from $t$. On this interval the supremum and logarithmic
integral of $\delta$ are bounded by
$C_\beta b^{-1}\sqrt{tJ}\,l^{-1+\eta+\alpha(\beta-1/2)}$,
uniformly small for fixed $b$ at small time. The integrated error
$\int(E-R_0)_+\,du/u$ is at most
$C+C\sum_{j<n}\sqrt{d_j}=O(1)+o(\log l)$ uniformly by (1)
and Cauchy-Schwarz. Integration of the tangent inequality gives
$$
 V(u)\ge c l (u/t)^\beta \exp(-o(\log l)).
$$
For precision the error in the exponent is bounded by
$C_\beta\sum_{j<n}\sqrt{d_j}$ plus a constant independent of $b$
once the integral of $\delta$ is at most one. For large $l$ the
sum with its coefficient is at most $(\eta/2)\log l$. Choose
$b$ smaller than half the resulting constant and the initial
lower bound. The bootstrap reaches $u_0^*$ and there $V$ grows
at least as $b l^{1-\eta-\alpha\beta}$. The original energy
estimate then gives distance at least one. The fixed-distance
mixture proves the power estimate. Bounded $l$ away from zero
uses the fixed-distance estimate directly. Returning to physical
time preserves the powers by deterministic clock comparability.

## 3. Scope and a switching example

The finite partition condition of reset coordinates implies (1)
in the same clock. For $j\ge1$ approximate by the step function
on the slab. The error adds at most $2\epsilon$ per average.
A jump at backward distance $r>0$ costs at most
$C(r/u_j)1_{r\le u_j}$ by comparing with the profile at the
left end of the suffix. Its sum over $j$ is bounded by a geometric
series. Divide by $n$ then let $\epsilon$ decrease.

For a strict example, on each slab $[a,2a)$, $a=2^{-k}$,
alternate two fixed distinct bounded uniformly elliptic Lipschitz
profiles at the dates $a+a2^{-2^i}$, $i=1,2,\dots$, using the
same two profiles on all slabs. Prescribe either value at endpoints.
No finite partition works for sufficiently small tolerance because
the switching dates accumulate at $a$ from the right.

To check uniformity in (1), omit the first two octaves. The
remaining suffixes intersect at most two slabs of lengths comparable
to $t$. Slab boundaries contribute a bounded total by the single
jump argument. In each slab choose a baseline profile away from
the accumulation point and express the changes as signed jumps
supported between $a$ and $a+a2^{-2^i}$. This expansion has
absolutely summable integrated lengths. For the first $n$ octaves
the jumps with support length at least $t2^{-n}$ number
$O(1+\log(n+1))$. Each support interval costs a bounded total
by applying the single jump estimate to its two endpoints.
The smaller lengths have sum $O(t2^{-n})$, so their total cost
is $O(1)$ after summing inverse octave lengths. This proves (1)
uniformly. The example concerns only the scalar condition.

Mere measurability does not guarantee (1): alternating the two
profiles on successive **ordinary dyadic** distance annuli to
the left of each of a sequence of terminal dates tending to zero
can keep every sufficiently short suffix at those dates mixed.
The condition and the remaining joint assumptions are not proved
under (H), (L), (C). No Lean verification is claimed.
