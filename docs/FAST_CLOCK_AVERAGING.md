# Fast temporal averaging on polynomial wings

Assume (H). For every small $t$ suppose there is a deterministic
profile $m_t(x)$ with uniform positive bounds and spatial Lipschitz
constant such that
$$
 \sup_{0\le u\le t}\sup_x
 \left|\int_{t-u}^t(a(r,x)/m_t(x)-1)\,dr\right|
 \le C_N t^N \quad\text{for every }N>0. \tag{1}
$$
Constants may depend on $N$. This is a signed integral, not an
integral of absolute values. Then on either ray, for each fixed
$M$ and $0<\alpha<1$,
$$
 Q_t(l)\le C_{M,\alpha}t(1+l)^{-\alpha}q_t(l),
 \qquad a_*\le l\le t^{-M}.
$$
Consequently the [half-power comparison](HALF_POWER_PERSISTENCE.md)
applies under its remaining joint hypotheses, by the polynomial
window argument of [terminal integral contrast](TERMINAL_INTEGRAL_CONTRAST.md).
No scalar claim is made beyond polynomial windows.

## 1. A clock error smaller than the tail

Fix $M>0$. Work with the original scalar diffusion in outward
coordinates and set $b(r,x)=a(r,x)/m_t(x)-1$. For any prescribed
$P,K>0$, uniformly for transitions starting at any time $s\in[0,t]$
and any point, for sufficiently small $t$,
$$
 \Pr\left(\sup_{s\le v\le t}
 \left|\int_s^v b(r,X_r)\,dr\right|>t^P\right)\le e^{-t^{-K}}. \tag{2}
$$
Indeed mollify $b$ in space at radius $\delta=t^{P+2}$ and use
the primitive $G(v,x)=\int_s^v b_\delta(r,x)\,dr$.
By (1) its spatial derivatives of orders $i=0,1,2$ are bounded
by $C_N t^N\delta^{-i}$ by differentiating the convolution kernel.
Itô's formula expresses the integral of $b_\delta$ as an endpoint
term, drift terms bounded by $C_N t^{N+1}\delta^{-2}$ and a martingale
of bracket at most $C_N t^{2N+1}\delta^{-2}$.
Time smoothing justifies this formula for measurable time dependence:
on each compact spatial interval the integrand is bounded and
uniformly Lipschitz, so time convolution converges in local
$L^1$ of the spatial supremum norm by finite nets. Localize and
then remove the spatial cutoff. The unmollified error is $O(t\delta)$.
Choose $N$ large after $K,P$ and use the exponential martingale
maximum bound, proving (2).

Fix $\alpha<1$ positive, $l\in[1,t^{-M}]$, $u_0=t l^{-\alpha}$.
Choose $P>3+2M$ and $K>5+4M$. Change price coordinate once to
$z(x)=\int_0^x m_t(y)^{-1/2}dy$. Write $\sigma^2=a/m_t$ for
the transformed variance evaluated along the path. The transformed
drift is uniformly bounded as in terminal integral contrast.
Under conditioning on $X_t\ge l$, (2) with $s=0$ still holds
except on a set of vanishing probability by the scalar Gaussian
lower tail $c\exp(-C l^2/t)$. Thus the backward clock
$A(u)=\int_{t-u}^t\sigma^2\,dr$ obeys
$|A(u)-u|\le2t^P$ simultaneously on $[u_0,t]$.

## 2. Lower transition probabilities without independence

For $u\in[u_0,t]$ and a starting displacement with
$d=(z(l)-z(X_{t-u}))_+\le C_0 l$, the unconditioned probability
of ending above threshold has negative logarithm at most
$$
 \frac{d^2}{2(u-t^P)}+C d/\sqrt u+C .
$$
Indeed run the martingale as a clocked Brownian motion and
require a value in an interval of length $\sqrt u$ starting at
$d+Bu+2\sqrt u$ at clock $u-t^P$, with subsequent downward
excursion at most $\sqrt u$ until $u+t^P$. Here $B$ bounds the
drift. The Brownian probability has the stated lower bound up to
constants. Subtract the exceptional probability (2) for this
transition, without conditioning the Brownian motion on its clock.
The subtracted term is less than half the bound uniformly since
$l^2/u\le t^{-1-(2+\alpha)M}$. Brownian motion may be extended
after the terminal clock.

## 3. Use realized variance as the reverse time

Use the conditioned drift $h$, energy $H(u)=\int_{t-u}^t h^2$
and $J=1+\log(2+l^2/t)$ of [endpoint power](SCALAR_ENDPOINT_POWER.md).
On its simultaneous good event $H(t)\le C(1+l^2/t)$.
Include the martingale oscillation bounds for the transformed
price and the preceding clock event. As in that note, by choosing
the fixed probability tolerances small enough the intersection
has conditional probability at least one half. In particular
$d\le C_0 l$ throughout by bounded volatility, Cauchy-Schwarz
and the transformed martingale bound. The log density identity
and section 2 therefore give
$$
 \sqrt{uH(u)}\le (1+O(t^P/u_0))d+C\sqrt{uJ}.
$$
Use deterministic rational durations first and then continuity.
Set $V(u)=\int_{t-u}^t \sigma |h|\,dr$. The displacement bound gives
$d\le V(u)+C\sqrt{uJ}$ and $V(t)\ge c l$. Hence
$$
 1\le E=\frac{A H}{V^2}\le
 (1+C t^P/u_0+C\sqrt{uJ}/V)^2 .
$$
Here the lower bound is Cauchy-Schwarz. In the increasing variable
$A$ one has $dH/dA=(dV/dA)^2$ almost everywhere. This is why
fast oscillation of the instantaneous volatility does not cost
a fixed contrast factor.

Choose $1<\beta<1/\alpha$ and $R_0>1$ with
$\beta=R_0+\sqrt{R_0(R_0-1)}$. Bootstrap
$V(u)\ge b l(A(u)/A(t))^\beta$ from $t$ backwards.
Then $\sqrt{uJ}/V\le C b^{-1}\sqrt{tJ}
 l^{-1+\alpha(\beta-1/2)}=o(1)$ uniformly for fixed $b$.
Thus $E\le R_0$. With $w=d\log V/d\log A$,
$$
 d\log E/d\log A=1+w^2/E-2w
 \ge(2\beta/R_0-2)(w-\beta).
$$
Integration gives $V(u)\ge c' l(A(u)/A(t))^\beta$ with
$c'$ independent of $b$. Choose $b<c'/2$ below the initial
constant, then take $t$ small. Continuation reaches $u_0$.
Since $V(u_0)\ge c''l^{1-\alpha\beta}$, the energy inequality
forces the original price distance to be at least one for large
$l$. The original-coordinate first-hit argument gives the claim.

## 4. A fast oscillatory target

For $s>0$ take $a(s,x)=2+\sin x\,\sin(\exp(1/s))$ and $m_t=2$.
Substituting $v=\exp(1/s)$ bounds the absolute value of the signed
integral from zero to $t$ by $2t^2 e^{-1/t}$ using integration by
parts with decreasing amplitude $1/(v\log^2 v)$. Subtracting two
primitives gives (1). The same calculation for the doubled phase
shows that on dyadic suffixes of polynomial length ending at $t$
the sine has mean tending to zero and mean square tending to $1/2$.
Thus its mean absolute deviation stays bounded below, unlike the
unmodulated slab Cesàro test. This example verifies the scalar
condition only. Neither (1) nor the remaining joint assumptions
follow here from (H), (L), (C). This note is not Lean verified.
