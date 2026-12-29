# Removing the translating part of the conditional score

Use the SDE, smooth strip identities and notation of
[automatic entrance](AUTOMATIC_ENTROPY_ENTRANCE.md), including
$D\ge c l^2-k$ with $k$ only locally integrable away from zero.
Take a joint point start. Replace the exponential score assumption
and the scalar central lower bound as follows.

For each $\nu=\pi,\mu$ suppose, in the factor variable,
$$
 \partial_x\nu=-\partial_y(\nu v_\nu)+\nu r_\nu,\qquad
 \nu(v_\nu^2)\le\delta^2,\qquad
 B^2=\pi(r_\pi^2)+\mu(r_\mu^2).
$$
Require the integration by parts against $h$ (bounded $h$ and
square integrability suffice by cutoffs). Set
$$
 W_*=B^2+b_V^2(1+k+S^2+|\partial_x\log a|^2).
$$
Assume $\int q\exp(W_*/j(t))dx\le M$ with positive integrable $j$.
Assume on each square of radius $A\sqrt t$ about the joint start
that $c_A/t\le p\le C_A/t$ for small times, or alternatively
$\pi(h^2)\le Kt\pi(h_y^2)$ uniformly near zero.
For sufficiently small $\delta$ and $\|\rho\|_\infty$ depending
on the ellipticity, contrast and curvature bounds, path uniqueness
holds. The score $S^2$ itself may now be of order $1/t$.

## Local estimates

Write $N^2=\pi(h_y^2)$. For both conditional measures,
$$
 |\int h\,\partial_x\nu|\le K(\delta N+BH)=:U.
$$
Consequently $|e|\le U$ and $|\pi(z)|\le U$ by differentiation
of $\pi(h)=0$. In the [coercivity calculation](SYMMETRIC_PRICE_CURVATURE.md)
this gives
$$
 |u|\le K\sqrt{\mathcal D}+U,\qquad
 \mu(z^2/(1-h^2))\le K(\mathcal D+U^2).
$$
The term $Ceu$ costs an arbitrarily small fraction of $\mathcal D$
plus a constant times $U^2$. For the other score term, subtract
the mean before estimating:
$$
 |m\mu(z\,\partial_x\log\mu)|
 =|m\mu((z-u)\partial_x\log\mu)|
 \le K b_V H S\sqrt{\mathcal D}.
$$
The signed curvature integration is unchanged, with $|lme|$
costing an arbitrarily small fraction of $l^2m^2$ plus $K U^2$.
Thus the zero-correlation estimate has right side
$K\delta^2 Y+K\int qW_*H^2$ while retaining positive fractions
of $Z,L,Y$ in the notation of the entrance note.

In its mixed identity the term $B_0'(m)m_x$ uses
$m_x=u+e$ and $u^2\le\mu(z^2)$. Every raw score in
$\partial_x\log R$ is multiplied by $B_0=O(m)$, hence its square
costs only $K b_V^2 H^2 S^2$ after conditional integration.
The mixed bound becomes
$$
 K|\rho|\sqrt Y\left(Z+L+\delta^2Y+\int qW_*H^2\right)^{1/2}.
$$
Absorption for small parameters gives
$2E'+d(Z+Y+L)\le K\int q W_*H^2$ with $d>0$.
In particular $Z+Y$ is integrable down to zero by bounded entropy
and Jensen without an entrance assumption.

## Joint trace without differentiating the density

Choose dates with $t(Z+Y)\to0$. On the fixed square $[-A,A]^2$
rescale $h$ about the start by $\sqrt t$ in both variables.
The lower bound on $p$ controls the squared Lebesgue gradient norm
of this rescaling by $K_A t(Z+Y)$ by ellipticity. Ordinary square
Poincaré and the upper density bound imply that $h$ differs from
a constant in $L^1(p)$ on the shrinking square by $o(1)$.
Since $\int ph=0$ and $|h|\le1$, the integral of $p|h|$ on the
whole plane is at most twice the error plus twice the outside
probability. Bounded SDE coefficients make this probability
$O(A^{-2})$ uniformly near zero. Send $A$ to infinity.
Under the alternative conditional inequality one directly has
$\int ph^2\le K' tY$. Either way $E$ tends to zero on the sequence.
The previous Osgood and linear restart arguments apply.

## Check on the singular Gaussian scale

For a conditional Gaussian $\pi=N(d(t)+\gamma x,\tau^2t)$
with fixed $\tau>0$, take $v_\pi=v_\mu=\gamma$, $r_\pi=0$.
Writing $D_\gamma=\partial_x+\gamma\partial_y$ gives
$r_\mu=D_\gamma\log V-\mu(D_\gamma\log V)$ by normalization.
For bounded first derivatives of $\log V$, this is bounded while
$S^2=O(1+1/t)$ by bounded contrast. Lipschitz continuity gives
$b_V^2=O(t)$ by Gaussian variance, and conditional Poincaré
holds since $\pi(h)=0$. Hence $W_*$ is bounded near zero when
$k=O(1/t)$ and $\partial_x\log a$ is bounded. This checks the
scaling of the sufficient conditions only. General calibrated
solutions have not been shown to have these conditional estimates.
No Lean certification is claimed.
