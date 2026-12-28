# Absorbing the tilt by factor dissipation

## A conditional transfer with no price-dependent inverse mean cost

Use the notation of [Lyapunov entropy](LYAPUNOV_PAIR.md).
At fixed time and price let $p_0$ be the positive reference
conditional density $P_2$ on the factor interval $I$, and set
$$
 w=V/m_2,\quad A=U\eta^2(1-\rho^2),\quad
 g=\sqrt{P_1/p_0}-1,\quad
 S=\int_I w g^2 p_0,\quad H^2=\int_I g^2p_0.
$$
Assume finite positive means and local absolute continuity of $g$.
Use the centered primitive
$$
 K(y)=\int_{I\cap(y,\infty)}(w(z)-1)p_0(z)\,dz .
$$
A sufficient additional hypothesis on the reference alone is
$$
 K(y)^2\le b(t)^2 p_0(y)^2 A(y)w(y) . \tag{1}
$$
This version can be restrictive near zeros of $w$. More generally
allow $A(y)(w(y)+a(t))$ instead of $A(y)w(y)$ with $a(t)\ge0$.
Here $a(t)$ denotes an allowance, unrelated to the price target.
The constants are uniform in price. For positive-strip calculations
the conditional Fisher integral is
$$
 I_y=4\int_I A |g'|^2 p_0
 =\int_I A |\partial_y\log(P_1/p_0)|^2 P_1 .
$$
Use positive densities for the logarithmic identity. Then
$$
 S\le (2+a(t))H^2+b(t)^2 I_y . \tag{2}
$$
In particular this estimate does not require the two conditional
means to be comparable.

Indeed integration by parts gives
$S-H^2=2\int K g g'$. To justify the identity first clip $g$
to $[-j,j]$. The primitive vanishes at both ends because $w$
has mean one. For clipped functions the boundary term vanishes
and the right side is absolutely integrable by (1) with allowance
and Cauchy-Schwarz. Let $j$ increase, using $S<\infty$ from the
finite means, and assuming finite $I_y$ as otherwise the estimate
is vacuous for $b>0$. Thus
$$
 S\le H^2+b\sqrt{S+a H^2}\sqrt{I_y}
 \le H^2+(S+aH^2)/2+b^2I_y/2 .
$$
If $b=0$, $w=1$ almost everywhere and the claim is direct.

The larger-norm normalization inequality and reverse triangle
inequality give simultaneously
$$
 H_Q^2\le4S,\qquad
 (\sqrt{m_1/m_2}-1)^2\le S .
$$
Indeed the unnormalized vectors $\sqrt{wP_1}$ and
$\sqrt{wP_2}$ have norms $\sqrt{m_1/m_2}$ and one.
The [two probability metrics](TILTED_PAIR.md) are therefore
controlled by a linear entropy term and a derivative term.
This is a way around the three-site obstruction: the cost is
paid by the derivative of the density ratio, not by moments alone.

## Integrated form and a conditional closure step

Write $T=\int qH_Q^2$, $B=\int q(\sqrt{m_1/m_2}-1)^2$.
The common price marginal gives $\int qH^2\le E_U$. Completing
the square in the price component of the joint quadratic form
gives $\int q I_y\le I_U$. Consequently
$$
 T/4+B\le2(2+a) E_U+2 b^2 I_U . \tag{3}
$$
Suppose the weighted balance in Lyapunov entropy holds and one
can establish the *additional* mismatch estimate
$$
 \mathcal M\le c(t) E_U+D_R+I_U/2+
                d(t)(T/4+B)
$$
with nonnegative $c,d$, $c+d(2+a)$ integrable near zero and
$d b^2\le1/2$. Substitution gives
$$
 E_U'+3D_R/4+I_U/8
 \le [C+c/4+d(2+a)/2]E_U .
$$
Thus a zero weighted entropy trace along a sequence implies
one-time equality by Grönwall. Path identification still uses
fixed-coefficient uniqueness on positive strips and continuity.
In particular $b^2=O(t^2)$ can pay for a sufficiently small
multiple of $t^{-2}$ in front of the Fisher contribution in
(3), but does **not** make $d(2+a)$ integrable for such a rate.
The full mismatch estimate and trace have not been derived.

## Removing the entropy cost for a singular coefficient

Suppose also the reference has a factor Poincaré inequality
$\operatorname{Var}_{p_0} h\le C_P(t)\int A |h'|^2p_0$.
Then for $h=g+1$ we have $\int h^2 p_0=1$, $h\ge0$, so
$H^2=2(1-\int h p_0)\le2\operatorname{Var}_{p_0}h\le C_P I_y/2$.
Thus the alternative to (3) is
$
 T/4+B\le [(2+a)C_P+2b^2] I_U .
$
No integrability of $d$ itself is required in the closure step
if $d[(2+a)C_P+2b^2]\le1$ and $c$ is integrable. The same
left side remains with only $C+c/4$ on the right. For example
if $C_P=O(t)$ and $b^2=O(t)$ with bounded allowance this
absorbs a sufficiently small multiple of $1/t$. The Poincaré
inequality is an extra conditional measure assumption.

## Explicit reference profiles

These calculations verify only the section condition. They do
not assert that a conditional factor law in a calibrated model
is gamma or Gaussian.

### Positive factors and a range of multipliers

Suppose $p_0$ is gamma with shape $\alpha$ and scale $\theta$,
and $A(y)\ge c_0 y$. For $V=y$ the primitive is exactly
$K=y p_0/\alpha$ by differentiating $yp_0$. Thus $a=0$ and
$b^2=\theta/(c_0\alpha)$ work. The mean $\alpha\theta$ may
tend to zero.

More generally if $V$ is nondecreasing and $V(y)/y$ is
nonincreasing, $0\le K\le yp_0/\alpha$. Indeed the tilt by $V$
stochastically dominates the original law and is dominated by
the tilt by $y$. Both facts follow by taking the covariance
of a monotone likelihood ratio with an upper interval indicator.
To obtain (1) with allowance for sublinear $V$ one needs more
than this ordering at infinity. For $y\ge2\alpha\theta$ use
$(\log p_0)'(z)\le-1/(2\theta)$ for $z\ge y$ and
$w(z)\le w(y)z/y$. Then
$$
 K(y)/p_0(y)\le w(y)(2\theta+4\theta^2/y).
$$
Also $w(y)\le y/E[\min(Y,y)]$ by the two monotonicities.
For $\alpha$ in a fixed compact subinterval of $(0,\infty)$,
$E[\min(Y,2\alpha\theta)]\ge c\theta$ by scaling and positivity.
Consequently $K^2/(p_0^2 A)\le C\theta w(y)$ in this region.
For $y<2\alpha\theta$ the ordering bound gives
$K^2/(p_0^2 A)\le C\theta$. Thus $a=1$, $b^2=C\theta$ work
for the whole class, including $V=y^\gamma$ for $0\le\gamma\le1$.
All statements allow price-dependent profiles with uniform constants.

### Exponential multipliers on a real factor

For $p_0$ Gaussian with mean $\mu$ and variance $s^2$, take
$V=\exp(\lambda y)$. Then $w p_0$ is the translate by
$\lambda s^2$, and integrating the translation gives
$$
 K(y)/p_0(y)=\lambda s^2\int_0^1
 \exp(r\lambda(y-\mu)-r^2\lambda^2 s^2/2)\,dr .
$$
The integrand is $w(y)^r\exp(r(1-r)\lambda^2s^2/2)$.
Hence if $A\ge c_0(1+w)$, $a=1$ and
$b^2=\lambda^2s^4\exp(\lambda^2 s^2/4)/c_0$ suffice.
For example bounded means and variances, a uniformly positive
$\eta^2(1-\rho^2)$ and $U\ge c(1+\exp(\lambda y))$ imply the
stated lower bound on $A$. This is a sufficient profile check,
not a deduction of those hypotheses from the dynamics.

## Scope

The primitive is an explicit test on a reference conditional
density. No small-time price derivatives or reference score
estimate enter the section inequality. The new condition and
the weighted balance requirements are not part of (H), (L), (C).
This note is analytical and has not been verified in Lean.

[Centering the weighted entropy](CENTERED_LYAPUNOV.md) removes the derivative of the competing mean from the remainder and gives two conditional closure tests.
