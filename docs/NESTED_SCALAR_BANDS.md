# Adding scalar tail powers across nested price bands

Keep (H) and write $A(R)=1/(R+\sqrt{R(R-1)})$ for $R\ge1$.
On each ray let $l$ be the terminal displacement. Choose a fixed
partition $0=p_0<p_1<\dots<p_m=1$. For $i<m$ assume a limsup
bound $R_i$ on the same-date spatial contrast on
$[l-2l^{p_i},l+2l^{p_i}]$ as $l\to\infty$, uniformly in essential
time near zero. At $i=m$ take any global same-date contrast bound
$R_m$. Then the scalar tail estimate holds for every positive
power strictly below
$$
 \mathcal A=\sum_{i=1}^m (p_i-p_{i-1}) A(R_i).
$$
In particular $\mathcal A\ge1/2$ on both rays suffices for
the conditional uniqueness conclusion of
[half-power persistence](HALF_POWER_PERSISTENCE.md) with its
remaining autonomous joint assumptions, by section 3 of
[sublinear band contrast](SUBLINEAR_BAND_CONTRAST.md).
Partitions may differ across rays. A supremum of at least one
half over finite partitions works too, since the constants are
allowed to depend on the chosen exponent.

## One stage starting at a deterministic price and date

Set $w_i=l^{p_i}$, including $w_0=1$.
Choose $0<\gamma_i<(p_i-p_{i-1})A(R_i)$ and slightly enlarged
ratios $R_i'>1$ with
$\gamma_i\beta_i<p_i-p_{i-1}$, $\beta_i=1/A(R_i')$.
For a transition from $l-w_i$ with remaining physical time $T$,
condition on finishing at or above $l$. With conditional probability
at least one half, the price is at or below $l-w_{i-1}$ at the
start of a final interval of physical duration at most
$C_i T l^{-\gamma_i}$. The interval length here is deterministic
given the starting date.

Indeed normalize the clock by the infimum over the band of radius
$2w_i$ (globally at the last index), and denote the duration by
$t$. Apply the reverse argument of sublinear band contrast with
inner radius $w_i$ and cutoff $u_0=t l^{-\gamma_i}$. Translation
of the starting date and price leaves all global constants uniform.
For clarity, the entropy clock bound under conditioning now uses
the initial displacement $w_i$ and is at most $C(1+w_i^2/t)$,
so the same logarithmic error $J=1+\log(2+l^2/t)$ works.
The maximal price bound uses $O(1+\log l)$ intervals as before.
On the good event the final overshoot is at most one, and the
backward path reaches the inner boundary by duration $t$ since
it starts there in forward time.

If the first backward exit has duration below $u_0$, the global
energy estimate and last-interval oscillation bound force
$d(u_0)\ge c w_i$ by the argument of section 1 of the linked
note. Otherwise the exit is through the lower boundary and the
reverse estimate starts with control length at least $c w_i$.
The integrated bootstrap error is at most
$C\sqrt{tJ}\,l^{-p_i+\gamma_i(\beta_i-1/2)}=o(1)$.
Consequently $d(u_0)\ge c' l^{p_i-\gamma_i\beta_i}$
after absorbing the martingale error. Both alternatives exceed
$w_{i-1}$ for large $l$, uniformly for sufficiently small $t$.
The conversion back to physical duration costs a bounded factor.

## Nested first hits

Start with the full scalar transition at $i=m$. At the deterministic
date from the stage estimate retain only paths at or below
$l-w_{m-1}$ and take their first subsequent hit of this level.
Every retained tail path hits it. The strong Markov mixture of
the resulting transitions has at least half the original terminal
tail mass and is dominated as a terminal measure by the original
law. The restriction before taking the hit uses only information
available by the hit. In particular the energy good event itself
is **not** used to select the mixture.

Repeat for each component, conditioning on its starting date,
using the deterministic clock conversion at that date. These
dates are measurable functions of the starting date by inversion
of the continuous strictly increasing clock. Iteration preserves
domination of terminal measures and retains at least $2^{-m}$
of the original tail. The final mixture starts at $l-1$ with
remaining durations at most
$$
 T_{\max}=\left(\prod_i C_i\right)T_{\rm initial}
 l^{-\sum_i\gamma_i}.
$$
Apply the uniform distance-one bound to each component and
integrate. The mixture density at $l$ is bounded by the original
density there by continuity and measure domination: near $l$ the
Gaussian upper kernel from $l-1$ is uniformly bounded even as
duration vanishes. Zero-duration components at $l-1$ contribute
nothing. This proves the power $\sum_i\gamma_i$, giving the stated
result by choice of the exponents.

## A target with oscillating wings

For $a(t,x)=2+\sin((1+|x-x_0|)^{1/2})$ the global ratio is three.
At each $p<1/2$ the band contrast tends to one by the mean value
theorem. For $p>1/2$ the phase range on the band diverges, so its
contrast is three for large $l$. The previous near-linear band
criterion does not apply. The new two-stage supremum is at least
$$
 \tfrac12+\tfrac12 A(3)>\tfrac12 .
$$
This checks the scalar input only. Spatial Lipschitz continuity
alone need not yield any improvement of the band ratios on
growing bands, as $2+\sin(x-x_0)$ illustrates. Thus the argument
does not cover arbitrary (H) by itself. No Lean check is claimed.
