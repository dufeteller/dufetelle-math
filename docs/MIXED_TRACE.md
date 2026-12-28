# Joint initial trace with nonvanishing correlation

[Ordinary entropy comparison](ORTHOGONAL_PRICE.md) uses this trace for path uniqueness under extra conditional score and dispersion bounds.

## Result and scope

Take the assumptions of [central Fisher](CENTRAL_FISHER.md) for two
calibrated laws with the same coefficients, with finite initial factor
support $y_i$ of masses $\pi_i>0$. Assume additionally $d,\rho$ uniformly
spatially Lipschitz. Here $V(t,x,y)$ can depend on all three arguments
as in that note. Neither small contrast nor decay of correlation is
required. In particular any constant $|\rho|<1$ is allowed.

Use the clock $u=\int_0^t a(l,x_0)dl/(2\epsilon^2)$ and on label $i$
the coordinates $z=(x-x_0)/\epsilon$, $w=(y-y_i)/\epsilon$.
For each label the difference of the two rescaled subdensities tends
to zero in space-time $L^1$ on every $[c,C]\times\mathbb R^2$,
$0<c<C$. Also the bounded Lipschitz distance between their rescaled
path sublaws on $C([0,C],\mathbb R^2)$ tends to zero.
This compares the laws at the **same scales**. The common subsequential
limit may depend on the sequence when the time coefficients oscillate.

## Limiting operator

Use the compactness argument of [price comparison](PRICE_CURRENT.md)
through extraction of the labeled limits. Bounded mixed fluxes give
the same spatial smoothing estimate, since a mixed derivative of a
mollifier costs at most a constant times the inverse squared radius.
Write $v_i=V(0,x_0,y_i)$, $B=v_i/M_*(u,z)$ with the common frozen
mean from the central estimate. Along a common subsequence take
weak-star limits in bounded clock intervals of
$$
 D_\epsilon=d(t,x_0,y_i)/a(t,x_0),\qquad
 C_\epsilon=\rho(t,x_0,y_i)\sqrt{D_\epsilon}
$$
where $t=t_\epsilon(u)$. Denote them by $D,C_0$. Positivity of the
quadratic forms $D_\epsilon-2b C_\epsilon+\kappa^2 b^2$
for rational $b$ gives $C_0^2\le\kappa^2 D$ almost everywhere,
including $\kappa=0$. One must not replace the limit of the product
by the product of separate limits.

On label $i$ the limit generator is
$$
 \mathcal L_u=B\partial_{zz}
       +2C_0\sqrt B\,\partial_{zw}+D\partial_{ww}.
$$
Indeed $a(t,x_0+\epsilon z)/a(t,x_0)$ tends uniformly to one locally,
$V$ freezes by continuity at the initial site, and the denominator
converges locally in measure away from zero. The error in replacing
the space-dependent entries by $B,C_\epsilon\sqrt B,D_\epsilon$
vanishes in integrated expectation by boundedness, strong local
density convergence and tightness. The drifts vanish.

For path limits test the martingale identities on an interval away
from zero against bounded continuous functions of earlier positions
and smooth compactly supported spatial tests. After the above replacement,
the expected tested spatial derivatives multiplied by $B$ or $\sqrt B$
as appropriate converge at each time by weak path convergence and
continuity in space of the frozen profile. Bounded convergence gives
strong convergence in clock $L^1$, enough for the remaining deterministic
weak-star factors. Thus each path limit solves the displayed martingale
problem. Bounded coefficients and continuity extend to zero. All these
arguments may be made under the conditional law given the initial label.

## Direct uniqueness of one-time limits

For two limiting sublaws let $g(u,z)$ be the Fourier transform with
kernel $e^{-i\xi w}$ of their density difference in the factor coordinate.
Equivalently transform the measures. The price projection of each label
is dominated by the total centered heat kernel, so $|g|$ is dominated
by twice that kernel. Spatial cutoffs in the weak equation give
$$
 g_u=(Bg)_{zz}+2i\xi(C_0\sqrt B\,g)_z-\xi^2Dg.
$$
The integral over price solves the scalar damping equation with zero
initial value by the common starting atom, hence vanishes. Thus
$U=\int_{-\infty}^z g$ satisfies $\|U(u)\|_2^2=O(\sqrt u)$ by the
two Gaussian tails, and
$$
 U_u=(BU_z)_z+2i\xi C_0\sqrt B\,U_z-\xi^2DU .
$$
The integration constant vanishes by testing at minus infinity.
On positive strips $U\in L^2(H^1)$ and $U_u\in L^2(H^{-1})$.
Testing the real and imaginary parts by themselves gives the identity
$$
 -\tfrac12\partial_u\|U\|_2^2=
 \int |\sqrt B\,U_z+i\xi C_0 U|^2
       +\xi^2(D-C_0^2)|U|^2\,dz .
$$
The right side is nonnegative. Letting the starting time decrease to
zero gives $U=0$. Fourier uniqueness and weak continuity identify every
date. By strong compactness this proves the asserted scaled $L^1$
comparison along the full family of scales.

## Path limits and the original problem

On every positive strip a triangular representation uses
$dZ=\sqrt{2B}\,dW_1$ and
$dW=\sqrt2 C_0\,dW_1+\sqrt{2(D-C_0^2)}\,dW_2$
for independent Brownian drivers, where $W$ denotes the scaled factor.
The frozen center is locally Lipschitz in price uniformly on each such
strip by its finite-level profile formula and positivity. Thus stopped
Lipschitz uniqueness and boundedness give unique path laws on that strip
from the already identified starting marginal. Exhaustion and continuity
give equality of the limiting path laws. Tightness now implies the
claimed bounded Lipschitz distance assertion by contradiction.

Under the additional Gaussian reference lower bound of price comparison
the same log truncation there gives a sequence of vanishing relative
entropies also for nonzero initial correlation. For variable bounded
$V$ the tilted entropy at a fixed date is bounded by the ordinary
relative entropy times $\sup V$ by the chain rule for tilting, or use
the absolute log estimate in that proof. No time derivative of $V$ is
used for this trace.

This removes the vanishing-correlation requirement **only at the trace
step**. In [mixed comparison](MIXED_CURRENT.md) the production bound
still contains $R(t)^2\beta^2$. Its coefficient can behave as $1/t$
for constant correlation. Matching scaled paths does not identify
the original nonlinear path laws.
