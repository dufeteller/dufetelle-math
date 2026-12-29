# Automatic price doubling by translating terminal events

This supplies the scalar input in [time-window Fisher entrance](TIME_WINDOW_FISHER_ENTRANCE.md)
and [median entrance](MEDIAN_WINDOW_ENTRANCE.md) for a class of
targets. It does not require two-sided heat kernel derivative estimates.

Assume the scalar log price variance has the form
$a(t,x)=k(t)\sigma(t,x)^2$, with $k$ measurable and bounded above
and below by positive constants. Assume $\sigma$ likewise bounded
and positive, $C^{1,2}$ with bounded $\sigma_t,\sigma_x,\sigma_{xx}$.
Then for every fixed $c>0$ the common price law satisfies
$$
 q_t([x-h,x+h])\le C_c q_t([x-h/2,x+h/2]),\quad
 0<h\le c\sqrt t/R,\qquad R=\sqrt{1+(x-x_0)^2/t}.
$$
In particular arbitrary measurable time changes of a smooth
time-independent spatial volatility are included. More generally
the proof only uses a uniformly bi-Lipschitz deterministic space
transform centered at $x_0$ giving additive deterministic uniformly
nondegenerate noise and a uniformly Lipschitz drift bounded at zero.

## 1. Reduce to an additive scalar equation

By [scalar identification](ONE_SIDED_TUBE_ENTRANCE.md), the price
marginals agree with those of the scalar SDE having drift $-a/2$
and volatility $\sqrt a$. This comparison is only for marginals.
The scalar equation has Lipschitz coefficients in space. Set
$F(t,x)=\int_{x_0}^x \sigma(t,u)^{-1}du$ and $Z=F(t,X)$ for
that equation. Then
$$
 dZ=b(t,Z)dt+\sqrt{k(t)}dW,\quad Z_0=0,\qquad
 b(t,F(t,x))=F_t(t,x)-k(t)(\sigma+\sigma_x)(t,x)/2 .
$$
The stated derivative bounds give the required drift properties.
One need not differentiate $k$.

## 2. Compare translated events with a probability-dependent cost

Write $P_t(I)=\mathbb P(Z_t\in I)$. For any shift $d$,
$Z_s+sd/t$ has drift $b(s,\cdot)$ at its shifted state plus
a controlled drift whose ratio to $\sqrt{k(s)}$ is bounded by
$C_T |d|/t$. Its squared integral is at most $K=C_T d^2/t$.
By Girsanov, the density changing the controlled process to the
original law has inverse with $p$-th moment under the new measure
at most $\exp((p^2-p)K/2)$ for $p>1$, by the exponential martingale
and deterministic energy bound. Hölder gives for $0<P_t(I)<1$
$$
 P_t(I+d)\le e^{(p-1)K/2}P_t(I)^{1-1/p}.
$$
Here translate by $-d$ and test membership in $I$.
Taking $p=1+\sqrt{2\log(1/P_t(I))/K}$ gives
$$
 P_t(I+d)\le P_t(I)\exp\!\left(\sqrt{2K\log(1/P_t(I))}\right).
$$
Indeed each of the two exponent costs is at most half the displayed
exponent. Zero shift is immediate.

## 3. A small interval lower bound

For $0<r\le\sqrt t$ the independent Gaussian integral
$G_s=\int_0^s\sqrt{k}dW$ has probability at least $c r/\sqrt t$
of ending in $[-r,r]$ while staying inside $[-M\sqrt t,M\sqrt t]$
for a sufficiently large fixed $M$. To see this, condition on
$G_t$ and use the deterministic time-changed Brownian bridge,
whose centered supremum divided by $\sqrt t$ is uniformly tight.
Stop the drift at first exit of this larger interval. Its change
of measure has uniformly bounded energy on $[0,t]$ by linear growth
and $t\le T$. Cauchy–Schwarz as above gives
$P_t([-r,r])\ge c_T(r/\sqrt t)^2$, since the stopped equation and
the original agree before exit. One may take the confinement event
strictly inside the stopping boundary.

For $I=[z-r,z+r]$ use the comparison of Section 2 with $p=2$
to shift back to the central interval. Thus
$$
 \log(1/P_t(I))\le C_T(1+z^2/t+\log(\sqrt t/r)).
$$
This step also proves strict positivity by absolute continuity.

## 4. Doubling

Take $z=F(t,x)$ and $r=c_0 h$ with $c_0$ sufficiently small
depending on $c$ and the transform bounds. Then $r\le\sqrt t$
and $I$ is inside the image of the half interval. The image of
the large interval is covered by a bounded number of translates
of $I$ with $|d|\le C h$. By Sections 2–3 each probability ratio
has logarithm at most
$$
 C(h/\sqrt t)\left(R+\sqrt{\log(\sqrt t/r)}\right).
$$
This is uniformly bounded by the radius restriction and boundedness
of $u\sqrt{\log(1/u)}$ for $0<u\le1$. Summing proves the claim.

Consequently the median-window theorem needs no separate scalar
doubling assumption for these targets. The two local averaged
conditions on the reference law remain, and the target regularity
above is additional to the measurable bounded setting. The argument
has not been checked in Lean.
