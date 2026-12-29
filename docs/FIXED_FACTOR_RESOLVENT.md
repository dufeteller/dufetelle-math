# A fixed factor resolvent replaces the raw conditional density test

This is an alternative sufficient criterion for nonlinear path-law
uniqueness. It does not use the previous Fisher-window hypotheses.
The approximation concerns conditional probabilities at **one fixed
physical factor resolution**. It is still an additional condition.

Use the joint point SDE and bounded elliptic assumptions of
[dissipative entrance](DISSIPATIVE_TUBE_ENTRANCE.md). The scalar
target may be bounded measurable and uniformly positive provided its
scalar price density is locally bounded on positive time-price strips. Require
bounded first and second factor derivatives of $V,s,b$ uniformly
(weak derivatives suffice). Keep the autonomous factor and
$|\rho(t)|\le\rho_*<1$. Let $\pi$ be the conditional factor
probability of one reference law. Define
$$
 K_e(y)=(2e)^{-1}\exp(-|y|/e),\quad S\mu=K_e*\mu,\quad
 (1-e^2\partial_{yy})S\mu=\mu .
$$
Choose sufficiently small fixed $e>0$. Suppose there is a positive
probability density $r(t,x,y)$ in the factor such that
$$
 \int (S\pi-r)^2/r\le\eta^2,\quad
 |\partial_y\log r|\le1/e,\qquad
 |\partial_t\log r|+|\partial_x\log r|^2
 \le G(t)(1+|x-x_0|^2), \tag{1}
$$
with $\eta$ sufficiently small, $G$ integrable on $[0,T]$ and
locally bounded away from time zero. Use locally Lipschitz log
profiles on positive strips and assume $w=1/r\le C_e\exp(C_e
(|x-x_0|+|y-y_0|))$. The first condition holds almost everywhere
for the time-price marginal. Smallness of $e,\eta$ depends on
coefficient bounds and the correlation gap, not on $G,C_e$.
Then the nonlinear laws coincide on continuous path space.

## 1. Inverting the smoothing inside products

At a fixed price and time use the norm of $L^2(w\,dy)$.
Translation by $h$ costs at most $\exp(|h|/(2e))$. Thus convolution
by $K_e,K_e'$ costs at most $2,2/e$ respectively. For a bounded
factor multiplier $m$ with two bounded derivatives and $U=S\mu$,
$$
 S(m\mu)=mU+2e^2 K_e'*(m'U)-e^2 K_e*(m''U). \tag{2}
$$
Apply $1-e^2\partial_{yy}$ to $mU$ to verify the identity.
In particular the error costs $O(e)\|U\|_w$ even for signed
measures. Its factor derivative costs $O(1)\|U\|_w$ since
$e^2 K_e''=K_e-\delta_0$. This last estimate is important for
the factor diffusion. Integration also gives
$\int m\,d\mu=\int(m-e^2 m'')U$ by cutoff or Fubini.

## 2. The nonlinear coercivity survives

Use the state difference $d$ and right tail $P$ of the linked
proof, as measures in the factor, and set $D=Sd$, $U=SP$.
By [scalar identification](ONE_SIDED_TUBE_ENTRANCE.md) the
price law has common density $q$ square integrable on positive
strips; disintegrate $d=q(\pi_1-\pi)$ there. Thus $U_x=-D$,
$\int D=0$ and $J=\langle d,V\rangle$ (integration against the signed
difference) satisfies
$$
 |J-J_0|\le K e^2\|D\|_w,\qquad J_0=\int V D ,
$$
because $\int 1/w=1$. Put $n_r=\int Vr$, $n_2=\int V\,d\pi$.
Likewise $|n_2-n_r|\le K(e^2+\eta)$.
With $v=aV/n_1$, the exact price and mixed fluxes of
[conditional symmetrization](APPROXIMATE_CONDITIONAL_SYMMETRIZER.md)
after smoothing are
$$
 SZ=v(D-rJ_0/n_r)+E_1,\qquad
 SC_0=\rho s\sqrt v\left(D-
 \frac{rJ_0}{\sqrt{n_2}(\sqrt{n_1}+\sqrt{n_2})}\right)+E_2,
 \quad \|E_i\|_w\le K(e+\eta)\|D\|_w .
$$
Indeed apply (2) separately to the difference and the reference
probability, using $\|S\pi\|_w\le1+\eta$. Where $q=0$ the
difference and these two fluxes vanish.

For $D_0=D-rJ_0/n_r$ we have $\int VD_0=0$ and
$\|D\|_w\le2\|D_0\|_w$. Hence the price pairing is
$\int wv D_0^2$ up to the stated errors. The mixed flux has
leading part $\rho s\sqrt v D_0$ plus a bounded multiple of
$rJ_0 s\sqrt v$. Its pairing with $wU_y$ costs the correlation
fraction of the two principal squares (with the factor two in
the energy identity), plus $K\|D\|_w\|U\|_w$ by integrating
$\int s\sqrt v U_y$ by parts. Here $wr=1$.
Finally $\partial_y S(s^2 P)=s^2 U_y+O_{L^2(w)}(\|U\|_w)$
by (2), and $\|S(bP)\|_w\le K\|U\|_w$.
Thus the principal terms leave a fixed positive multiple of
$\|D\|_w^2+\|U_y\|_w^2$ after choosing $e,\eta$ small and
allowing a lower order $K\|U\|_w^2$. No derivative of $r$
enters this smallness choice.

## 3. Initial trace and global energy

The smoothed tail equation is
$$
 U_t=-(\partial_x SZ+SZ)/2-\partial_y SC_0+
 \partial_{yy}S(s^2P)/2-\partial_y S(bP).
$$
On compact price regions on positive strips all its first-order
fluxes lie in the required weighted square spaces. Indeed, the upper
bound on $w$ alone could grow too fast for $K_e$, but the log
slope gives the sharper bound
$w(t,x,y)\le C_e e^{C_e|x-x_0|}e^{|y-y_0|/e}$.
Thus for either law
$$
 \|S(q\pi_i)\|_w^2\le C_{e,K}q^2 \int e^{|y-y_0|/e}d\pi_i
$$
on a compact price set $K$. For this proof assume the scalar
density $q$ is locally bounded on compact positive time-price
strips, in addition to scalar identification. This makes the
right side integrable by the unconditional factor exponential
moments. The same argument applies to bounded flux multipliers
and $K_e'$ for fixed $e$. This scalar local boundedness is an
additional hypothesis of the theorem, satisfied for example in
[the scalar bridge class](SCALAR_BRIDGE_SCORE.md).

For $P$ use the outward half-line according to the sign of
$x-x_0$, possible since the autonomous factor marginals agree.
Minkowski, the preceding kernel estimate and Cauchy–Schwarz
with the bounded-coefficient SDE tails give
$$
 \int w U^2dy\le C_e e^{-c|x-x_0|^2/t}.
$$
Indeed the squared norm is bounded by a constant times
$e^{C_e|x-x_0|}$ times the outward price probability times an
unconditional factor exponential moment. The linear exponent
is absorbed by the Gaussian with constants on the fixed horizon.
Thus $E(t)=\iint w U^2\le C_e\sqrt t$ and $E(0+)=0$.

Test the strip equation by $2wU$ with compact price cutoff.
The local energy chain rule follows by time averaging on compact
sets and factor cutoff, since $U,U_x,U_y$ and the divergence
fluxes are locally square integrable with the weighted bounds
just proved. Factor cutoff errors vanish by these bounds.
Terms with log derivatives of the weight cost by Young at most
a small fraction of dissipation plus
$K_e(1+G(t))(1+|x-x_0|^2)wU^2$.
Let price cutoffs increase to one, absorbing their derivative
terms before using the Gaussian tail. For positive strip endpoints
one obtains the integral energy inequality with right side
$K_e(1+G(t))E\log(C/E)$, by splitting the Gaussian tail at
$|x-x_0|^2=C'\log(C/E)$ with $C$ sufficiently large.
Let the initial endpoint decrease to zero. Osgood gives $E=0$.
Invert the resolvent and differentiate in price to identify the
state laws almost everywhere in time, hence at every date by
weak continuity. For the resulting fixed conditional means
apply the separate dominated-cylinder restart of the conditional
symmetrization note. This identifies the path laws.

## 4. A test directly on probabilities

One may take $r=S\nu$ for probability kernels $\nu$ satisfying
the regularity and growth tests of (1) after smoothing. The factor
log slope is automatic. For any coupling of $\pi,\nu$ with
coordinates $Y,Z$, mixture Cauchy–Schwarz and the kernel ratio
give
$$
 \int (S\pi-S\nu)^2/(S\nu)\le
 E[(\exp(|Y-Z|/e)-1)^2].
$$
For example if $\nu$ is a point at a fixed Lipschitz graph $m(x)$
through the initial point and the right side is uniformly small,
all metric tests hold. The criterion permits singular conditional
profiles as an analytical input. It does not show that an arbitrary
existence law admits such a metric. Uniform ellipticity, factor
regularity and the extra scalar and metric hypotheses remain.
No Lean check is claimed.
