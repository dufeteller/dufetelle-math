# Nonlinear path uniqueness by a price tail in factor H^{-1}

This is a restricted theorem on the real line. It requires no conditional
score, regularity of the conditional means, or small-time density ratio.

## Statement

Consider continuous weak solutions with common initial law $(x_0,Y_0)$,
$$
 dX=-aV/(2n)\,dt+\sqrt{aV/n}\,dW,\qquad
 dY=b(t,Y)\,dt+s(t)\,dB,\qquad d[W,B]=\rho(t)\,dt,
$$
where $n=E[V(t,X,Y)\mid X]$. Take bounded measurable coefficients,
$a(t,x),s(t)$ uniformly positive, $b$ uniformly Lipschitz in $y$.
Require a common price density $q$ with
$\int_0^T\int e^x q^2 dx\,dt<\infty$ (in particular a scalar Gaussian
upper bound suffices). Assume after removing a positive deterministic
factor depending on $(t,x)$ that $V=1+h(t,x,y)$, with
$$
 L=\sup_{t,x}(\|h\|_\infty+\|h_y\|_\infty+\|h\|_{H^1}/\sqrt2)<1,
 \quad m=\inf V>0,\quad M=\sup V.
$$
All function norms are in the real factor variable with continuous
representatives. Put $r=\sqrt V$, and
$$
 K=\sup_{t,x}\left(\frac{\|r\|_\infty+\|r_y\|_\infty}{\sqrt m}
 +\frac{\sqrt M\|h\|_{H^1}}{2\sqrt2\,m^{3/2}}\right).
$$
If $\|\rho\|_\infty K<\sqrt{(1-L)/M}$, the laws of $(X,Y)$
on continuous path space agree. For instance $h=\eta(t,x)e^{-y^2}$
works for sufficiently small bounded amplitude for any fixed correlation
bound strictly below one. The target has no small contrast requirement.

## 1. Flux estimates

Use $H=H^{-1}(\mathbb R)$ dual to the standard inhomogeneous $H^1$.
The evaluation norm is $1/\sqrt2$ by the kernel $e^{-|y|}/2$.
Thus probability measures have norm at most $1/\sqrt2$.
Multiplication by $f$ costs at most $\|f\|_\infty+\|f'\|_\infty$
by the product rule and duality.

Write $p_i=q\pi_i$ for disintegration at each price, $d=p_1-p_2$,
$Z=a(Vp_1/n_1-Vp_2/n_2)$ and
$C=\rho s\sqrt a(rp_1/\sqrt{n_1}-rp_2/\sqrt{n_2})$.
Since $d$ has zero mass,
$$
 Z=(a/n_1)(d+hd-d(h)V\pi_2/n_2).
$$
The last normalized measure is a probability. Consequently
$$
 (d,Z)_H\ge a(1-L)\|d\|_H^2/M,\qquad
 \|C\|_H\le |\rho|s\sqrt a K\|d\|_H.
$$
The latter follows by splitting at $n_1$ and using the Lipschitz
constant of the inverse square root on $[m,M]$. Both fluxes also
have an upper norm bound by a constant times $q$.

## 2. Energy and initial condition

Let $P=Td$ with $T$ the right price tail of
[integrated scale pairing](INTEGRATED_SCALE_PAIRING.md).
Use $\|\cdot\|_e$ for the $L^2(e^x dx;H)$ norm. Itô testing gives
$$
 P_t=-(Z_x+Z)/2+\partial_y C+
 s^2\partial_{yy}P/2-\partial_y(bP).
$$
Here $b,s$ commute with the tail. Equivalently test against the price
primitive of a compact test, bounded with compactly supported derivatives.
With $E=\|P\|_e^2$ the resulting identity is
$$
 E'=-\langle d,Z\rangle_e-2\langle P_y,C\rangle_e
 -s^2\|P_y\|_e^2+2\langle P_y,bP\rangle_e .
$$
To justify this, project in factor frequency to $[-N,N]$ on all
terms including the entire product $bP$. The price chain rule follows
as in the linked note, with projected factor derivatives bounded.
In fact $P,P_x,Z,C,bP$ are square integrable in the weighted space
by the tail bound and density assumption. Young's inequality absorbs
half the projected factor dissipation and bounds its time integral
uniformly in $N$ using the unprojected norms of $C,bP,d,Z$ and the
initial energy. Monotone convergence in frequency then gives
$P_y$ square integrable and strong convergence of all projected
pairings. This proves the integrated identity.

For clarity the initial energy vanishes even for random $Y_0$.
Each tail equals $E[1_{x<X_t}\delta_{Y_t}]$ before subtraction.
The indicator difference has squared price norm $|e^{X_t}-e^{x_0}|$,
whose expectation tends to zero by continuity and uniform exponential
moments from bounded price coefficients. At fixed initial indicator,
$\|\delta_{Y_t}-\delta_{Y_0}\|_H^2=1-e^{-|Y_t-Y_0|}$ tends to zero
in expectation. The same reasoning gives continuity at all dates.

By the strict correlation condition the first three terms are at most
$-c(\|\sqrt a\,d\|_e^2+s^2\|P_y\|_e^2)$ for some $c>0$ by the
positive definite two-by-two quadratic form. The drift costs half
the remaining factor dissipation plus a constant times $E$.
Grönwall yields $P=0$ and hence identical joint laws at every date.

## 3. From dates to paths

Choose a common Borel mean version in $[m,M]$ since the joint laws
agree and changes on a $dt\,q_t dx$ null set do not affect either
stochastic equation. At a deterministic time $u$ weight each law
by the same indicator of a cylinder event up to $u$ for which the
weighted joint laws at $u$ agree. Their later time densities in price
are dominated by $q$, and the forward identities still hold by testing
martingale increments against this past event. The difference now
need not have zero mass at fixed price. With the **fixed** mean,
$Z=aVd/n$ and $C=\rho s\sqrt a\,rd/\sqrt n$ directly satisfy the same
bounds by multiplication alone. The initial tail difference at $u$
is zero. Repeating the argument gives equality of these weighted laws
at every later date. Induction over cylinder times and continuity of
paths prove the claim.

This argument does not cover arbitrary multipliers, general factor
diffusions or all six applications under (H), (L), (C). It is an
analytical proof without Lean certification.
