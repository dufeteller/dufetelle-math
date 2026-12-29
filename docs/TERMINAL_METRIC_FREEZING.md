# Freezing a spatial metric on short terminal intervals

## A conditional comparison criterion

Use the joint hypotheses of [polynomial windows](POLYNOMIAL_PRICE_WINDOWS.md)
section 2, deleting the extra scalar hazard bound. In particular keep
the bounded elliptic joint point setting, ordinary uniform reference
factor transport in first Wasserstein distance, the monotone Lipschitz
representation in a bounded Lipschitz profile, bounded drift, strip,
trace and score hypotheses. Keep (H). Define the normalized shape
$A(t,x)=a(t,x)/a(t,x_0)$. For every $\lambda>0$ assume that
$$
 D_\lambda(t)=\sup_{0<u\le t^{1+\lambda}}
 \frac1u\int_{t-u}^t\|A(s,\cdot)-A(t,\cdot)\|_\infty\,ds
 \longrightarrow0 \tag{1}
$$
in measure on shrinking slabs: the fraction of $[s,2s]$ where
$D_\lambda>\epsilon$ tends to zero for each fixed $\epsilon>0$.
The norm is on the entire price line. Spatial continuity allows
a countable dense set in its definition.

Then the joint laws at every date and the trajectory laws agree.
There is no periodicity, decay of spatial slope, or numerical
restriction on the logarithmic production coefficient. Condition
(1) is extra. It allows arbitrary measurable common time scaling
within the ellipticity bounds.

For example take $a(t,x)=c(t)(2+F(x)\sin((\log t)^2))$ near zero
with bounded positive $c$ separated from zero and any Lipschitz
$|F|\le1$. The shape variation is $O(t^\lambda|\log t|)$ on the
indicated intervals. More generally the sine may be replaced by
any fixed bounded measurable periodic function of $\log t$ of
absolute value at most one. After the logarithmic change of time
the averages are bounded by a constant times one-sided averages
over lengths at most $C t^\lambda$. Almost everywhere Lebesgue
differentiation on one period and bounded convergence give (1)
on the translated log slabs of fixed length. No initial limit of
the shape is needed.

## 1. Scalar bound at good dates

For any $\nu>0$ and $0<\alpha<1$, outside a set of dates of
vanishing slab fraction,
$$
 Q_t(l)\le C t l^{-\alpha}q_t(l)\qquad(l\ge t^{-\nu}) . \tag{2}
$$
All constants and exceptional dates are independent of $l$ and
the ray. First make the deterministic time change
$\tau=\int_0^t a(s,x_0)\,ds$. The transformed variance is $A$,
with the same signed half-variance drift convention. Time and
clock time are comparable, and a bad set of vanishing slab
fraction retains this property by covering the transformed slab
by finitely many comparable slabs. A suffix of clock length
$\tau l^{-\delta}$ corresponds to physical length at most
$C t^{1+\nu\delta} \le t^{1+\nu\delta/2}$ at small times.
Thus at good dates every shorter clock suffix has average shape
error at most $\epsilon$ for any fixed tolerance, using (1) with
$\lambda=\nu\delta/2$ and adjusting for bounded clock speed.

Condition the scalar diffusion on exceeding $l$ as in
[terminal control length](SCALAR_SUFFIX_CONTROL.md). Write $V,H$
for the terminal control length and energy in clock time,
$J=1+\log(2+l^2/\tau)$. Choose a fixed
$\beta_0>R+\sqrt{R(R-1)}$ for the global ellipticity ratio $R$
of the normalized variance. Choose $\beta_1>1$ close to one and
then $\delta\in(0,\alpha)$ so small that
$$
 \delta\beta_0<1,\qquad
 \xi=1-\delta\beta_0-(\alpha-\delta)\beta_1>0 .
$$
On the common good event of the terminal control proof,
$$
 V(u_1)\ge c l^{1-\delta\beta_0},\qquad u_1=\tau l^{-\delta}.
$$
Indeed use its deterministic reverse estimate with exponent
$\beta_0$ up to this cutoff. We need also the martingale estimates
below down to $u_0=\tau l^{-\alpha}$. The energy martingale
increment estimate there already holds at every duration.
The two bounded-volatility martingales, before and after the
spatial change below, satisfy the same dyadic maximal estimates
down to $u_0$ by a union bound, increasing constants to retain
conditioned probability at least one half.

## 2. A nearly unit reverse estimate

At this fixed terminal date use the deterministic coordinate
$z(x)=\int_{x_0}^x A(t,w)^{-1/2}dw$ in the outward orientation.
It is uniformly bi-Lipschitz with Lipschitz derivative. The
one-dimensional Itô formula gives bounded drift and variance
$B(s,x)=A(s,x)/A(t,x)$ in normalized clock time, with $s$
denoting the corresponding physical date. The formula follows
also by spatial smoothing using absolute continuity of occupation
time in space, first under the original law then under conditioning.
For every $u\le u_1$ the integrated variance on that suffix is
between $(1-C\epsilon)u$ and $(1+C\epsilon)u$ for every path.
For $d_z(u)$ the positive part of the terminal threshold in this
coordinate minus the current coordinate, the Brownian lower
bound in section 1 of terminal control length therefore yields
$$
 u H(u)\le (1+\eta)d_z(u)^2+C_\eta uJ
$$
for arbitrarily small fixed $\eta>0$ by choosing $\epsilon$ and
the martingale increment tolerance small. Only the integrated clock
bounds enter this lower probability estimate, so isolated instants
of large shape error are permitted.

Under conditioning the transformed control drift is $\sqrt B\,h$.
Since $\int_{\rm suffix}|\sqrt B-1|^2\le C\epsilon u$,
$$
 d_z(u)\le V(u)+C\sqrt{\epsilon uH(u)}+C_\eta\sqrt{uJ},
 \qquad u_0\le u\le u_1 .
$$
Taking square roots of the preceding energy inequality and absorbing
the middle term gives $uH\le R_1 V^2+C uJ$ with $R_1>1$ as close
to one as desired. Choose $R_2>R_1$ with
$R_2+\sqrt{R_2(R_2-1)}=\beta_1$. The deterministic logarithmic
derivative estimate of the linked proof now gives
$$
 V(u)\ge c l^{1-\delta\beta_0}(u/u_1)^{\beta_1}
 \quad(u_0\le u\le u_1).
$$
Indeed the lower bound is at least $c l^\xi$ throughout, whose
square divided by $\tau J$ diverges uniformly as $\tau$ decreases.
This excludes first contact with the additive-error cutoff.
Since $V^2\le uH$, the energy inequality forces
$d_z(u_0)\ge c' l^\xi$ at small times. The physical price then
lies at least one unit below threshold with conditional probability
at least one half at the beginning of the last interval. Mixing
over the next hit of $l-1$ gives (2) by the fixed-distance estimate,
as in section 3 of terminal control length.

## 3. Exceptional dates do not require a clock upper bound

Fix a polynomial window exponent $M>0$. Choose $0<\nu<1/3$
and then $\alpha<1$ with $3M(1-\alpha)<1$. On a slab $[s,2s]$
the fraction of peak dates up to $4s^{-\nu}$ away from a fixed
central interval is $O_d(s^{1-3\nu})$ by the ordinary spatial
argument in [the entropy barrier](ENTROPY_WINDOW_BARRIER.md).
Discard the exceptional dates of (2) once for all larger shells.

On each remaining shell $[L,2L]$, $L\ge 2s^{-\nu}$, (2) gives
$g=Q/C_{\rm excess}\ge c L^\alpha/t$ on the enlarged shell by
integrating the tail bound outwards. A variance peak above fixed
height $2d$ forces a fixed width by ordinary transport. The cutoff
calculation of [level flux](EXCESS_LEVEL_FLUX.md) therefore gives
$\int g k v\,dl\ge c_d L^{3\alpha}/t^3$ on that date.
The upper budget $\int_s^{2s}\int g k v\le C L^3/s$ holds
on the **whole** slab under (H), including bad dates. Hence the
fraction of good dates with such a peak is $O_d(sL^{3(1-\alpha)})$.
Dyadic summation to $s^{-M}$ tends to zero. This proves the
polynomial window criterion, including the case of windows entirely
inside the first range. The entropy comparison and the fixed-law
step on positive strips give the two uniqueness conclusions.

The argument does not derive (1) from arbitrary measurable (H),
nor the reference transport or entropy inputs from the model.
It is analytical and has not been checked in Lean.

[Local spatial ratios](LOCAL_SPATIAL_RATIOS.md) gives a separate condition without a temporal modulus.
