# Normalized marginal weights remove the scalar clock and score derivative bounds

Use [entropy fluxes](ENTROPY_FLUX_WITHOUT_ENVELOPE.md) in its
classical setting. Keep $|B|=|\partial_l\log q|\le KR$ on the
rectangle (with a fixed price buffer of width $1/R$ in base
units), but **drop both** $|C|\le KR^2$ and $|P_l|\le KR^2$.
Here $C=q_u/q$ and $P=a_l+2aB+ka$. The reference still solves
the transport equation of [scalar-clock transport](TRANSPORTED_RECTANGLE_ENTROPY.md).
Below we also allow approximate references. The scalar coefficient
$a$ still has bounded first spatial derivative. No uniform time
derivative of $q$ or second price derivative of $q,a$ enters.

## 1. Work with the scalar equation before taking absolute values

Use $A=aq$, $S=A_l+kA$ so that $S_l=2q_u$ and
$|S|\le KRq$. Write $g=V/n_f$, $T_f=gf$, $J=s\sqrt v f$,
$M=(n_f-n_h)^2/(n_f n_h)$ and $e=f\log(f/h)-f+h$.
The exact conditional equation multiplied by $q$ has price part
$$
 2q f_u=\partial_l(A\partial_l T_f)+S\partial_l T_f
          +2q_u(T_f-f)+\text{mixed and factor terms}.
$$
Take a smooth compactly supported nonnegative price test $\phi$
possibly varying with time. In $2\partial_u\int q\phi H$,
transport of $h$, the clock term and differentiation of $q$
together contribute exactly
$$
 2\int q_u\phi\left(\int ge\,dz-M\right)dl
$$
by the transport identity. Differentiation of $\phi$ separately
gives $2\int q\phi_u H$. The price flux with the bare logarithm
has multiplier $D=\phi S-A\phi_l$. By the product identity of
the parent note its divergence term gives $-\int D_l\int ge$.
But
$$
 D_l=2q_u\phi+kA\phi_l-A\phi_{ll}.
$$
Consequently the entire $q_u$ term left over is
$-2\int q_u\phi M=\int S(\phi_l M+\phi M_l)$.
The other flux terms cost at most
$K\int q(|\phi_l|+|\phi_{ll}|)H$.

Pinsker and the uniform bounds on $V$ give $M\le KH$.
The derivative of the smooth function $(r-s)^2/(rs)$ on the
compact positive moment range is bounded by $K|r-s|$.
Differentiating both moments and using Cauchy–Schwarz therefore gives
$$
 |M_l|\le K\sqrt H(1+\sqrt I+\sqrt{G_*}).
$$
Thus the remaining scalar term costs at most
$$
 \epsilon\int q\phi I+K_\epsilon\int q\phi(1+G_*)
 +K_\epsilon\int q(R^2\phi+|\phi_l|^2/\phi)H .
$$
The bare-logarithm remainder uses the same estimate since
$|D|\le Kq(R\phi+|\phi_l|)$. The mixed coefficient with bare
logarithm is $2\rho B q\phi$ and is handled as in the parent proof.
The centered interior dissipation is unchanged, now with weight
$q\phi$. This proves
$$
 \frac d{du}\int q\phi H+c\int q\phi I
 \le K\int q\phi(1+G_*)+
 K\int q(R^2\phi+|\phi_u|+|\phi_{ll}|+|\phi_l|^2/\phi)H. \tag{1}
$$
Ratios on the zero set are interpreted as in the parent cutoff argument.

## 2. Undo the price weight even across a wide rectangle

Let $Q(u,l)$ be convolution of $q$ with a smooth probability
bump supported in $[-1/R,1/R]$ at fixed base scale. The score
bound gives $Q\asymp q$ locally with constants independent of
$R$. Differentiating the kernel gives $|Q_l|\le KRQ$ and
$|Q_{ll}|\le KR^2Q$. Also $|Q_u|\le KR^2 Q$ by the scalar weak
equation, moving both spatial derivatives onto the kernel.
No lower bound on the absolute size of the price density is needed.

Take $\phi=\psi/Q$ with the parent cutoff $\psi=\beta^{2m}$.
The energy $\int(q/Q)\psi H$ is uniformly comparable to
$\int\psi H$ and the dissipation dominates $c'\int\psi I$.
The last integral in (1) is at most
$$
 K\int(R^2\psi+|\psi''|+|\psi'|^2/\psi)H .
$$
In particular no factor exponential in $Rw$ is lost when $w$
exceeds the intrinsic radius. Apply the cutoff and Gronwall
argument of Section 3 of the parent note to the comparable energy
itself. With precisely its tests (3) this gives the same shrinking
Fisher estimate and hence its conditional uniqueness conclusion.

## 3. Optional inexact reference

For an arbitrary smooth positive probability reference write
$E=\partial_u\log h-C(V/n_h-1)$. Since $\int hE=0$, the additional
term in the entropy derivative is $-2\int q\phi\int(f-h)E$.
The square-root entropy estimate bounds it by
$$
 Kd^{-1}\int q\phi H+Kd\int q\phi\int(f+h)E^2,
 \qquad d=\tau/R^2 .
$$
The first term has bounded integrated Gronwall cost. It suffices
to add $d\int(f+h)E^2$ to the reference score test on $G_*$.
This permits testing a proposed profile directly. For exact
transport the added test vanishes.

Removing a uniform bound on $C$ from this estimate does not
bound the scores of the transported reference. The clock can
still affect those scores. Smooth positive densities, the first
price score bound, reference tests and other parent restrictions
remain. This is not a derivation under (H), (L), (C) and has not
been checked in Lean.
