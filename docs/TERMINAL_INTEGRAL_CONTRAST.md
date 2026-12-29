# A terminal integral contrast in a price coordinate

Assume (H) and work on either outward ray. For a large displacement
$l$ and a small terminal date $t$, allow a deterministic spatial
weight $m=m_{t,l}(x)$ bounded above and below by fixed positive
constants, uniformly Lipschitz, on the whole line. It is fixed
throughout the transition. Write
$$
 A_+(s)=\sup_x a(s,x)/m(x),\quad
 A_-(s)=\inf_x a(s,x)/m(x),\quad
 T=\int_0^t A_+(s)\,ds .
$$
Use outward coordinates in these formulas. For a fixed $0<\alpha<1$
assume for every suffix $[u,t]$ with
$\int_u^t A_+\ge T l^{-\alpha}$ that
$$
 \int_u^t A_+\le R\int_u^t A_-,
 \qquad R>1,\quad
 \alpha\big(R+\sqrt{R(R-1)}\big)<1 . \tag{1}
$$
The bounds are required uniformly for large $l$ and small $t$.
Then $Q_t(l)\le C t l^{-\alpha}q_t(l)$.
Thus if the ratio in (1) has uniform limsup at most $4/3$
for each fixed $\alpha<1/2$, the conditional trajectory uniqueness
result of [sublinear bands](SUBLINEAR_BAND_CONTRAST.md) applies
with its remaining joint inputs. The coordinate may depend on the
terminal pair, with no differentiation in those parameters.

## Proof

Use $z(x)=\int_0^x m(y)^{-1/2}\,dy$ and the deterministic clock
$\int_0^s A_+(r)\,dr$. By the one-dimensional Itô formula the
transformed drift is uniformly bounded, including the spatial
second derivative correction. For Lipschitz $m$ this follows also
by smooth approximation, since the derivative of $z$ is Lipschitz,
the second derivatives of its mollifications are bounded and
converge almost everywhere, and the law at positive times has a
density. The new variance lies between $A_-/A_+$ and one.
In particular the martingale clock on the last $v$ normalized
units lies in $[v/R,v]$ for every $T l^{-\alpha}\le v\le T$.
This is a pathwise bound from the deterministic envelopes. No
pointwise lower bound of $1/R$ is needed.

Condition on exceeding $z(l)$ at the terminal date. Use
$H,V,d,J$ of [endpoint power](SCALAR_ENDPOINT_POWER.md) in these
coordinates with $J=1+\log(2+l^2/T)$. On the same conditional
event of probability at least one half,
$$
 \sqrt{vH(v)}\le \sqrt R\,d(v)+C\sqrt{vJ},
 \qquad d(v)\le V(v)+C\sqrt{vJ},\qquad V(T)\ge c l
$$
simultaneously down to $v_0=T l^{-\alpha}$. Indeed in the original
transition probability lower bound use the Brownian value at
clock $v/R$ in an interval of length $\sqrt v$ beginning at
$d(v)+Bv+2\sqrt v$ and control the subsequent excursion to clock
$v$. This bounds the negative log probability by
$R d(v)^2/(2v)+C d(v)/\sqrt v+C$. The square-root argument,
simultaneous clock increments and dyadic price maximal bounds of
endpoint power apply unchanged. The initial entropy estimate
uses the full interval, included in (1), and $z(l)\asymp l$.
The upper variance one is used for the control length inequality.

Consequently $\sqrt{vH(v)}\le\sqrt R\,V(v)+C\sqrt{vJ}$.
The reverse estimate of endpoint power applies on $[v_0,T]$:
its integrated error bound is at most
$C\sqrt{TJ}\, l^{-1+\alpha(\beta-1/2)}$ with
$\beta=R+\sqrt{R(R-1)}$, uniformly small. Thus
$V(v_0)\ge c l^{1-\alpha\beta}$ and Cauchy-Schwarz gives
$d(v_0)\ge c' l^{1-\alpha\beta}$ for large $l$.
In the original coordinate this places the price below $l-1$.
The last interval has physical length at most $C t l^{-\alpha}$.
Apply the first-hit mixture in the **original** price coordinate,
where the fixed-distance estimate uses the original (H) bounds.
This proves the claim.

## Polynomial windows suffice

For the joint consequence only, one can require (1) for
$l_0\le l\le t^{-M}$ for each fixed finite $M$, allowing the
small-time cutoff to depend on $M$. Indeed the proof of
[half-power persistence](HALF_POWER_PERSISTENCE.md) uses only
polynomial active shells, including fixed enlargements and a
fixed number of neighboring slabs. Choose the input exponent
$M$ larger than the active exponent by at least two. To integrate
the tail for $C$ and the second excess $J_{\rm ex}$, on a shell
of radius $L$ use $Q(z)\le Q(l)\exp(-(z-l)/(C_1 D))$ for
$l\le z\le t^{-M}$, $D=s/L^\alpha$. Beyond the cutoff, Gaussian
upper bounds give a contribution to either excess bounded by
$C_2\exp(-c t^{-2M-1})$. This is negligible compared with $D^2 Q(l)$
by the Gaussian lower bound on the smaller window. For the
specific bound $J_{\rm ex}\le C_3 D C$, first obtain
$C(z)\le C_4 D Q(z)$ up to $t^{-M}/K$ by the same calculation,
choosing a large fixed $K$ to dominate the Gaussian lower exponent.
Integrate this inequality and use the Gaussian upper bound beyond
$t^{-M}/K$, negligible compared with $D C(l)$ on the active window.
These are the outward integrations in the clock and reset estimates.
The remaining half-power argument uses the near-endpoint choice of
$\alpha$ in section 3 of sublinear bands.

## Example

Put $m(x)=2+\sin x$ and $a(s,x)=m(x)$ except for times in
$[2^{-j},2^{-j}+\exp(-2^j)]$, $j\ge4$, when $a(s,x)=2-\sin x$.
This satisfies (H) and the spatial contrast is three at every
date, including on all sufficiently long bands. In the displayed
coordinate the residual ratio of spatial extrema is nine on the
exceptional dates. Nevertheless their total length before $t$ is
$O(\exp(-1/t))$ by summing the dyadic sequence. Each suffix in
(1) on the polynomial window has physical length at least
$c t^{1+M\alpha}$, so the integrated ratio tends uniformly to one.
This illustrates the scalar input, without asserting novelty
relative to periodic-target methods or verifying joint assumptions.
The integral condition has not been proved for arbitrary (H).
This note is analytical and not Lean verified.
