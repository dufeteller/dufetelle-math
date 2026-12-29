# Resetting the price coordinate at temporal changes

Assume (H). Suppose that for each $\epsilon>0$ there is a finite
$N_\epsilon$ such that each $[t/2,t]$ at small times can be split
into at most $N_\epsilon$ intervals on each of which $a(s,\cdot)$
lies within $\epsilon$ in spatial supremum norm of a fixed profile
from that interval, for almost every $s$. Profiles and partitions
may depend on $t$. No restriction is made on spatial contrast
beyond (H), or on the size of jumps between intervals.

Then on either ray the scalar power tail bound holds for **every**
$\alpha<1$ with $\alpha>0$. In particular the half-power estimate
needed in [half-power persistence](HALF_POWER_PERSISTENCE.md) holds.
Under that note's remaining joint assumptions one therefore gets
one-time equality and subsequently equality of trajectory laws.

## 1. One physical control for several coordinates

Use the notation of [endpoint power](SCALAR_ENDPOINT_POWER.md)
in physical time, with outward threshold $l\ge1$. Under conditioning
on the terminal tail, $H(u)=\int_{t-u}^t h^2$ and
$V(u)=\int_{t-u}^t |h|$ are the energy and length of the same
Brownian drift control throughout. Put $J=1+\log(2+l^2/t)$.
Fix $\alpha<1$ and $u_0=t l^{-\alpha}$. It suffices to consider
$l$ large enough that $u_0<t/2$.

For each approximating profile $m_i$ use the fixed coordinate
$z_i(x)=\int_0^x m_i(y)^{-1/2}dy$ on the **whole** horizon, without
changing time. Each has bounded transformed drift and spatially
uniform variance bounds by [terminal integral contrast](TERMINAL_INTEGRAL_CONTRAST.md).
Its diffusion coefficient is $\sigma_i=\sqrt{a/m_i}$, so the
controlled drift contribution in this coordinate is $\sigma_i h$.
The conditioning event and density martingale are common because
the coordinates are increasing.

Use the simultaneous log density martingale error bound of
endpoint power, together with the price martingale oscillation
bound for every coordinate and the original price on $[u_0,t]$.
There are at most $1+N_\epsilon$ price martingales, so increasing
the constant in $C_\epsilon\sqrt{uJ}$ gives a common event of
conditional probability at least one half by the same dyadic
union bound. On this event $V(t)\ge c l$ and the global variance
bounds give
$$
 \sqrt{uH(u)}\le C V(u)+C_\epsilon\sqrt{uJ}. \tag{1}
$$
Here the structural constants outside additive errors can be
chosen independent of the partition and tolerance.

## 2. The cost of the later intervals

Write the partition in backward durations
$0=r_0<r_1<\cdots<r_n=t/2$. For $r_{i-1}<u\le r_i$ use the
coordinate matched to the interval $[t-r_i,t-r_{i-1}]$ and put
$\rho=r_{i-1}/u$. Its variance differs from one by at most
$C\epsilon$ except on the last $r_{i-1}$ units of this suffix.
The unconditioned clock over the suffix is bounded below by
$u m_*$ where $m_*$ is the weighted average of $1-C\epsilon$
and the global lower variance bound with weights $1-\rho,\rho$
(take the lower bound at most one). Thus
$m_*^{-1/2}\le 1+C'(\epsilon+\rho)$ for small $\epsilon$.
The Brownian clock lower probability proof with lower clock
$u m_*$ and fixed upper clock $C u$ gives
$$
 \sqrt{uH(u)}\le m_*^{-1/2}
 [z_i(l)-z_i(X_{t-u})]_+ +C_\epsilon\sqrt{uJ}.
$$
This uses the original log density identity and needs no martingale
reset. Rational durations followed by continuity within each piece
suffice. By the controlled displacement bound the positive part is
at most
$$
 (1+C\epsilon)V(u)+C\sqrt{r_{i-1}H(u)}
       +C_\epsilon\sqrt{uJ}.
$$
Using (1) in the middle term gives, on the whole interval where
$\delta=\sqrt{uJ}/V(u)\le1$,
$$
 E=uH/V^2\le1+C(\epsilon+\sqrt\rho)+C_\epsilon'\delta
             +C_\epsilon'\delta^2 .
$$
Most importantly $\int_{r_{i-1}}^{r_i}\sqrt\rho\,du/u\le2$,
with zero contribution on the first piece. On $[t/2,t]$ in
backward duration the crude bound (1) suffices, at logarithmic
length $\log 2$.

## 3. Reverse integration

Choose $1<\beta<1/\alpha$ and then $R_0>1$ with
$\beta=R_0+\sqrt{R_0(R_0-1)}$. Take $\epsilon$ small enough that
$1+C\epsilon\le R_0$. Write $k=2\beta/R_0-2>0$ and
$w=uV'/V$. Completing the square exactly as in endpoint power gives
$$
 \frac{d\log E}{d\log u}\ge
 k(w-\beta)-(\beta/R_0)^2(E-R_0)_+ .
$$
Bootstrap $V(u)\ge b l(u/t)^\beta$ backwards from $t$. On that
interval $\sup\delta+\int\delta\,du/u$ is bounded by
$C_\beta b^{-1}\sqrt{tJ}\,l^{-1+\alpha(\beta-1/2)}$,
uniformly small for fixed $b$ as $t$ decreases. Thus the integral
of $(E-R_0)_+$ is at most $C(1+N_\epsilon)+1$ for sufficiently
small $t$. Also $1\le E\le C'$ by (1) once the additive error is
small. Integrating gives $V(u)\ge c_\epsilon l(u/t)^\beta$
with $c_\epsilon>0$ independent of $b$. Choose $b$ below half
this constant and the initial lower bound, then decrease $t$.
The bootstrap reaches $u_0$ by continuity.

At $u_0$, $V(u_0)\ge b l^{1-\alpha\beta}$. The original-coordinate
global energy bound $\sqrt{uH(u)}\le C d(u)+C_\epsilon\sqrt{uJ}$
with $d=(l-X_{t-u})_+$ and Cauchy-Schwarz therefore force
$d(u_0)\ge1$ for all sufficiently large $l$. The first-hit
mixture of [suffix control](SCALAR_SUFFIX_CONTROL.md) gives the
claimed power. Bounded displacements separated from zero use the
fixed-distance estimate.

## Scope

The partition assumption holds for uniformly bounded variation
in time on dyadic slabs in the spatial supremum norm, by splitting
at variation increments and isolating large jumps. It also holds
for arbitrary uniformly elliptic, uniformly spatially Lipschitz
profiles switched at dyadic dates, with no relation between
successive profiles. For example alternating $2+\sin x$ and
$2-\sin(\sqrt2 x)$ has no common spatial period. The hypothesis
is extra under mere measurable time dependence. This argument
does not derive the remaining joint inputs and is not Lean verified.
