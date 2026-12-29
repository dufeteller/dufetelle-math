# A necessary frequency of simultaneous score and variance peaks

Use the autonomous joint inputs of [path cost entropy](PATH_COST_ENTROPY.md)
without a half-power scalar assumption. Keep (H), bounded ellipticity,
the global score and first mean bounds, joint point and strip inputs.
Write $v$ for the reference conditional variance and
$J=1+\eta^{-1}\log R[\exp(\eta t|\nabla\log r|^2)]$
for the reference joint score envelope. Choose $C_0>0$ in the
unrestricted estimate $-y'\le C+C_0(y+L)/t$ of
[two growth estimates](TWO_GROWTH.md), with bounded dyadic averages
of $L$. Use any available scalar power $0<\alpha<1/2$ under (H)
and put
$$
 M_g=(1-\kappa)/(1-2\alpha),\qquad p_g=1+2M_g .
$$

## A test not involving a competitor

Take slabs $[s,2s]$, $s=2^{-j}$. For each radius $R_*$ set
$Y=R_*^2/s$, $h=s/R_*$. Partition the price line into intervals
of length $h$ starting from the initial price in both directions.
On each interval $I$ set
$$
 b_I(t)=\fint_I 1_{\{v\ge d\}}\min(1,J/Y)\,dx .
$$
Mark cells with $b_I(t)\ge\epsilon$ meeting
$aR_*\le|x-x_0|\le B R_*$. Let $P_s(R_*)$ be the supremum,
over absolutely continuous real paths with
$\int_s^{2s}|\dot\gamma|^2\le K Y$, of the fraction of slab time
within distance $\sqrt{s}$ of a marked cell. This is a numerical
supremum of measurable time integrals, not a path probability.

If the laws differ, for every $0<m<M_g$ and every sufficiently
large fixed $M$ there exist fixed $a,B,d,\epsilon,K,\theta>0$
such that the slabs with
$$
 \sup_{s^{-m}\le R_*\le s^{-M}} P_s(R_*)\ge\theta \tag{1}
$$
have strictly positive lower asymptotic frequency in $j$.
More precisely for each $0<\beta<\min(1,C_0)$ the constants can
be chosen to give lower frequency at least
$(p_g-\beta)/(C_0-\beta)$. If $C_0<p_g$ the growth estimates
already contradict a difference. In particular if the frequency
is zero for all such test parameters the one-time laws agree and
the separate strip argument gives trajectory equality. All the
tested sets use the reference only.

## 1. Passing from a pointwise potential to cell averages

Suppose a difference exists and take the actual
$Y=y(2s)$, $R_*=\sqrt{sY}$. The global term of the
[adaptive barrier](ADAPTIVE_ENTROPY_BARRIER.md) gives
$Y\ge c s^{-p_g}$, and unrestricted growth gives $Y\le C s^{-C_0}$
by dyadic integration. Thus this radius is tested eventually and
$R_*\to\infty$.

Use the notation of path cost entropy. In its estimate (2) retain
on the active region the integrand
$Z^2 1_{\{v\ge d\}}\min(1,J/Y)$ multiplied by $K_0Y$, where
$Z=\sqrt{Wq}H$. Indeed the part above $K_0(Y+L)$ is discarded by
exponential truncation and the extra $K_0L$ costs $K_0L E_W$.
The low variance, central and exterior estimates are unchanged.
On an unmarked active cell the integrated retained cost before
multiplication is at most
$$
 \epsilon h\sup_I Z^2\le
 C\epsilon\left(\int_I Z^2+h^2\int_I|Z'|^2\right).
$$
Sum over disjoint cells. Since $Yh^2=s$, the derivative estimate
in section 2 of path cost entropy, with the weight derivative kept
inside the integral, bounds the extra production per unit time by
$$
 C\epsilon\left[(Y+L+1)E_W/s+\int WqD^2+
 \int WqF|\phi_x|^2\right]+O(e^{-2Y}/s).
$$
Here $D^2$ is the relative dissipation and $\phi=\log W$.
The derivative term in the cited proof comes from
$\phi_x Z/2$ and hence permits this localized bound.
Choose $\epsilon$ small enough to absorb the dissipation and
increase the price gradient coefficient by a fixed amount.
On marked cells bound $Z^2\le WqF$ as usual.

## 2. A slab with little occupation

Use the value construction of path cost entropy for the union
of marked cells, with a majorant equal to one within $\sqrt{s}/4$
and vanishing beyond $\sqrt{s}/2$. Its measurability follows
from the finite number of relevant cells and their measurable
averages. Choose a fixed gradient coefficient larger than the
one in the preceding step. Every nonnegative payoff path has
kinetic integral at most $K Y$ for a fixed $K$. Paths starting
later extend constantly backwards. Off (1) the value is at most
$C\theta Y$. Smooth in space at radius $\sqrt{s}/4$ using the
squared kernel of [short flux chords](SHORT_FLUX_CHORD.md).
The second derivative cost after absorption integrates to $O(1)$,
which is $o(Y)$. The first derivative has polynomial size, as
required for the central truncation.

Given $\beta$, choose the central truncation parameter, the low
variance discount, $\epsilon$ and then $\theta$ sufficiently small.
The slab inequality gives
$E(2s)\le e^{\delta Y}(E(s)+C e^{-2Y})$ with
$0<\delta<2^\beta-1$ and $\delta<1/2$ for all sufficiently late
unmarked slabs. Therefore $y(s)\le2^\beta y(2s)$ on these slabs.

## 3. Counting the remaining slabs

On every slab unrestricted growth gives
$y(s)\le2^{C_0}y(2s)+O(1)$ by the bounded dyadic averages.
Since $y(2s)\ge c s^{-p_g}$ the additive errors in the logarithms
are summable. If $N_j$ of the first $j$ slabs satisfy (1), summing
base-two logarithms yields
$$
 p_g j-O(1)\le\log_2 y(2^{-j})\le
 \beta j+(C_0-\beta)N_j+O(1).
$$
This proves the frequency claim. In particular isolated exceptional
slabs or high scores confined to negligible fractions of every
price cell cannot alone sustain a difference. The proof does not
exclude the required frequency for general reference laws.
This analytical reduction has not been checked in Lean.
