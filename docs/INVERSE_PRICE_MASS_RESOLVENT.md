# An inverse power of local price mass removes scalar doubling

Use [fixed factor resolvent](FIXED_FACTOR_RESOLVENT.md) with
the [tilted-density justification](WEAK_CONTINUITY_RESOLVENT.md).
The scalar target can be arbitrary bounded measurable uniformly
positive. Keep the joint point, autonomous factor, correlation gap,
bounded ellipticity and bounded first and second factor derivatives
of the resolvent theorem. Require on one law only the centered
conditional moment of order $\beta>1/2$ and uniform spatial
bounded-Lipschitz continuity (1) of
[spatial-only resolvent](SPATIAL_ONLY_RESOLVENT.md).
Assume the [common order condition](COMMON_FACTOR_ORDER.md)
on the whole horizon: a bounded uniformly continuous score $U$
orders factor states with $V$ at every time-price pair and
$|V(y)-V(z)|\le\omega(|U(y)-U(z)|)$ there. In particular $U=V$
works for uniformly continuous $V$.
Then the nonlinear path laws agree. Neither doubling nor a time
modulus of the conditional probabilities is required.

## 1. Lower mass with a radius-independent Gaussian exponent

Put $R_x=\sqrt{1+(x-x_0)^2}$, $b=\delta/R_x$ with $0<\delta\le1$,
$\chi(l)=(1-((l-x)/b)^2)_+^4$ and $Q(t,x)=\int\chi\,dq_t$.
There are constants independent of $\delta$ such that
$$
 Q(t,x)\ge c\exp(-C|x-x_0|^2/t)
             \min(1,b/\sqrt t)^D . \tag{1}
$$
Indeed over any deterministic interval of length $s\le T$,
conditionally on its starting history, the price increment is a
Brownian motion with drift $-1/2$ evaluated at a clock between
$\lambda s$ and $\Lambda s$. This follows by time change of the
increment martingale, extending it beyond the interval if needed.
The Brownian motion is independent of the initial history; no
independence of the clock is needed. The probability of ending
within $c_0\sqrt s$ of $x$ from $l$ is at least
$c_1\exp(-C_1|x-l|^2/s)$ for any fixed $c_0>0$. Require the
drifted Brownian path at $\lambda s$ to be inside the half-radius
and its subsequent increments to stay in the other half-radius
through $\Lambda s$. Scaling gives a uniform positive confinement
probability for the bounded scaled drift.

First spend $t/2$ reaching within $\sqrt{t/2}$ of $x$. Repeatedly
spend half the remaining time reaching within the square root of
the new remaining time. Each additional step costs at most a fixed
factor in the lower bound. Once the remaining time $s$ is at most
$b^2/4$, spend it reaching within $\sqrt s$ of $x$. There are at
most $C+C\log^+(\sqrt t/b)$ steps. The bump is bounded below
there, proving (1). The price process itself suffices for this proof.

## 2. Charge bump derivatives to the signed scalar growth

Use the normalized bump average $\nu$ of the reference conditional
factor laws, and write
$$
 d\mu(l)=a(t,l)(\chi''-\chi')\,dq_t(l)/(2Q),\qquad
 H=\partial_t\log Q=\int d\mu,\qquad H_+=\max(H,0).
$$
The bump is fixed in time. Direct differentiation gives
$$
 \|\mu^-\|\le K b^{-2},\quad \|\mu\|\le H_++K b^{-2},
 \qquad
 Q^{-1}\int \frac{|\chi'|^2+|\partial_x\chi|^2}{\chi}\,dq_t
 \le K(H_++b^{-2}). \tag{2}
$$
Here primes differentiate the integration variable. For
$F(u)=(1-u^2)^4$ on $|u|<1$, $F''-bF'$ is bounded below by
$c(F')^2/F-KF$ uniformly for $0<b\le1$: the positive quadratic
edge term dominates the cubic term, and on compact interiors
increase $K$. Also $|\partial_x\chi|\le2|\chi'|$ since $|b'|\le1$.
Use ellipticity and integrate, setting zero quotients to zero.
In particular the first derivative integrals divided by $Q$
are at most $K\sqrt{H_++b^{-2}}$. No upper bound on $H_+$ is used.

## 3. A signed growth bound for the conditional metric

Use the smooth map $r(\nu)$ of Section 2 of the spatial-only
note, fixing its constants first. For small $\delta$ the spatial
modulus guarantees the required chi-square accuracy for $S\pi$
at the center. The contributing centers have uniformly bounded
displacement and polynomial growth by Section 1 there, using
(1) for support. Write $\omega_0(\delta)\to0$ for the spatial
bounded-Lipschitz modulus enlarged by the uniform modulus of $U$.
By centering the price derivative of the bump,
$$
 \|\nu_x\|_{(C_b^2)^*}\le K\omega_0(\delta)\sqrt{H_++b^{-2}}.
$$
For the time derivative test against any factor function $\varphi$
of bounded $C^2$ norm at most one. The quotient equation gives
$$
 \nu_t(\varphi)=\int\left(
 \frac{\operatorname{Cov}_{\pi_l}(\varphi,V_l)}{n_l}
 +\pi_l(\varphi)-\nu(\varphi)\right)d\mu(l)
 +O(1+\sqrt{H_++b^{-2}}),
$$
where subscripts $l$ denote evaluation, $n_l=\pi_l(V_l)$.
The mixed and factor tests give the displayed remainder by (2).
Put $J_l=\operatorname{Cov}_{\pi_l}(U_l,V_l)/n_l\ge0$,
$I=\int J_l\,d\mu^+$. The independent-pair estimate of the
common-order note with score separation $\xi>0$ gives
$$
 \|\nu_t\|_{(C_b^2)^*}\le
 K(\omega(\xi)+\omega_0(\delta))H_++K I/\xi+
 K_\xi(b^{-2}+\sqrt{H_+}).
$$
Use the bound on the negative measure for its contribution.
Choose a fixed smooth uniform approximation $U^\zeta$ to $U$
within $\zeta$ by extension and convolution, and put
$m=\nu(U^\zeta(t,x,\cdot))$. Testing the same identity directly
gives
$$
 m_t\ge I-K(\zeta+\omega_0(\delta))H_+
       -K_\zeta(b^{-2}+\sqrt{H_+}),\qquad
 |m_x|\le K_\zeta(1+\omega_0(\delta)\sqrt{H_++b^{-2}}).
$$
Indeed the covariance at $l$ changes by at most
$K(\zeta+\omega_0(\delta))$ in replacing its score, and the
centered test mean differs by the same bound, using the uniform
approximation and the uniform continuity of $U$ (for a bounded
uniformly continuous test use a bounded Lipschitz approximation,
enlarging $\omega_0$ by the resulting vanishing modulus).
Only lower order generator and spatial derivative constants
depend on the smooth approximation. All derivatives here are
local weak derivatives on positive strips. The weak equation and
(1) give locally Lipschitz bump integrals for bounded smooth tests.

## 4. Choose the mass power before the bump radius

Use the energy weight
$$
 w=Q^{-\alpha}\exp(-Pm)/r(\nu).
$$
For the fixed coefficient $C_0$ required by the energy inequality,
$$
 \partial_t\log w+C_0|\nabla\log w|^2\le C_\delta R_x^2 . \tag{3}
$$
Indeed the mass part contributes $-\alpha H$ and costs at most
$K C_0\alpha^2(H_++b^{-2})$ in the gradient square including
a fixed triangle inequality factor. Choose $\alpha>0$ small
for this absorption and the tail bound below. Choose $\xi$
small so the map constant times $K\omega(\xi)$ is below
$\alpha/16$, then $P$ large to absorb $K I/\xi$ including
the map constant. Next take $\zeta$ small for the error
$KP\zeta H_+$. With these fixed take $\delta$ small for accuracy
and all terms containing $\omega_0(\delta)$, including the squared
spatial derivatives. Absorb the remaining multiples of
$\sqrt{H_+}$ into a small fraction of $\alpha H_+$ plus constants.
The negative part of $H$ costs only $K b^{-2}$ by (2).
This proves (3) with all parameters except $t,x$ fixed.
There is no shrinking initial time interval or metric switch.

## 5. Energy and trajectory laws

The scalar multiplier of $1/r$ preserves the slice coercivity and
the resolvent product estimates by homogeneity. On compact price
regions of positive strips the tilted-density justification applies
unchanged by (1). In the energy calculation keep the signed time
derivative until (3) has been used. Local price cutoffs suffice.

The polynomial floor and polynomial center growth bound $1/r$
by a polynomial uniformly in time. By (1),
$Q^{-\alpha}\le C_\delta(1+R_x)^{D\alpha}
\exp(C\alpha|x-x_0|^2/t)$.
The uncorrected outward smoothed tail estimate of the fixed
resolvent argument has exponent $-c|x-x_0|^2/t$ with $c>0$
depending only on the bounded SDE coefficients: polynomial
moments affect prefactors only. Thus choosing $C\alpha<c/2$
before $\delta$ gives
$$
 \int w|SP_{\rm tail}|^2dy\le C_\delta e^{-c'|x-x_0|^2/t}.
$$
This justifies removing the price cutoff after absorbing its
errors, and gives energy $O(\sqrt t)$ at zero. Gaussian tail
splitting and (3) give the integral Osgood inequality with
modulus $C_\delta E\log(C'/E)$. The energy vanishes. Inversion
of the resolvent gives equality of state laws at every date by
weak continuity. The separate fixed-mean dominated-cylinder
restart of the parent proof then gives equality on continuous
path space.

This leaves the spatial continuity and centered moment of one
reference law, common order, joint point, bounded ellipticity
and the remaining factor coefficient conditions as assumptions.
No derivation under (H), (L), (C) or Lean certification is claimed.
