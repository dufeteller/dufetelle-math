# One-sided tube uniqueness with automatic price identification

In [dissipative entrance](DISSIPATIVE_TUBE_ENTRANCE.md) retain the
coefficient and joint point assumptions. Drop the common price
density and strip square integrability assumptions. Require the
conditional tube estimate only for law two, initially understood
almost everywhere for its own time-price measure. Law one need only
be a calibrated weak solution. The same local path uniqueness holds.

## 1. Scalar smoothing for a measurable target

Let $\mu_t$ be the price law. Calibration gives the distributional
equation $\partial_t\mu=((a\mu)_{xx}+(a\mu)_x)/2$ by conditional
expectation. The following argument also works for any bounded
adapted variance with the same ellipticity bounds by using its
conditional projection. Convolve in space with a nonnegative
smooth compact probability kernel of radius $\epsilon$. Write
$u=J_\epsilon\mu$, $v=J_\epsilon(a\mu)$, so
$\lambda u\le v\le\Lambda u$. Fix $0<T\le1$ and a smooth
probability density $g$ of width $\sqrt T$ centered at the start
(rescale a fixed compact bump). Put $P(x)=\int_x^\infty(u-g)$.
Then
$$
 \frac{d}{dt}\|P\|_2^2=-\int uv+\int gv-\int Pv
 \le -(\lambda/2)\|u\|_2^2+C(\|g\|_2^2+\|P\|_2^2).
$$
All smoothed tests follow by the scalar equation and spatial
integration by parts. The initial squared norm is $O(\sqrt T+\epsilon)$
by support and boundedness of the tails. Since $\|g\|_2^2=O(T^{-1/2})$,
Grönwall and weak compactness give a density $q$ in space-time with
$\int_0^T\int q^2\le C\sqrt T$. The same estimate on finite horizons
with horizon-dependent constants follows by the same argument.

Now subtract two scalar equations with the same $a$. For the tail
of the difference the same identity holds with $g=0$, $u=q_1-q_2$,
$v=au$, by strong space-time square convergence of the convolved
densities and fluxes. The tails converge in square norm by translation
continuity (finite first moments suffice for square integrability).
The initial difference vanishes. Grönwall and weak continuity identify
the price laws at every date, with densities needed only almost
everywhere in time.

## 2. Factor smoothing and a universal tail bound

The common autonomous factor law has a density $f_t$ satisfying
$\|f_t\|_4\le Ct^{-3/8}$ near zero. Here are details to avoid
assuming regularity of the joint law. Smooth the factor measure with
the rescaled probability kernel $J(z)=c(1+z^2)^{-3}$ and denote
the result by $u$. With $A=s^2$ its equation reads
$u_t=\partial_y(Au_y/2+R)$, $|R|\le Cu$. Indeed the derivative
commutator has kernel $J_\epsilon'(y-z)(A(z)-A(y))$, bounded by
$C J_\epsilon(y-z)$, and the drift is bounded.
Testing by $p u^{p-1}$ for $p=2,4$ gives
$$
 (\|u\|_p^p)'\le-c_p\|\partial_y u^{p/2}\|_2^2+C_p\|u\|_p^p.
$$
These tests are legitimate for fixed smoothing by cutoff and
integrability of the kernel derivatives. The one-dimensional Nash
inequality bounds the gradient square below by
$c\|u\|_p^{3p}/\|u\|_{p/2}^{2p}$. For $p=2$ mass one yields
$\|u\|_2^2\le Ct^{-1/2}$ by integrating the inverse square of the
exponentially discounted squared norm. For $p=4$ the gradient
lower bound becomes $ct^2(\|u\|_4^4)^3$, giving
$\|u\|_4^4\le Ct^{-3/2}$ in the same way. Pass to the limit weakly.

For each price cut, the signed tail $P$ of the joint difference
is a factor density with $|P|\le2 f_t$, since each submeasure
is dominated by the common factor marginal. The outward representation
and the bounded SDE give for the parent weight $w$,
$$
 \int w(t,x,y)^2 |P(x,y)|dy\le C e^{-c|x-x_0|^2/t}.
$$
Indeed Cauchy–Schwarz against each joint law bounds this by the
square root of the outward price probability times a polynomial
in $|x-x_0|/\sqrt t$ using bounded moments of the rescaled factor
and the Lipschitz center. Interpolating this weighted first moment
with the fourth moment by Hölder gives
$$
 \int w P^2\le
 \left(\int w^{3/2}|P|\right)^{2/3}
 \left(\int |P|^4\right)^{1/3}
 \le Ct^{-1/2}e^{-c'|x-x_0|^2/t},
$$
where these integrals are in $y$. This is the parent tail estimate
without either conditional tube assumption.

## 3. Obtain the missing joint density before subtracting fluxes

On a closed positive strip the reference joint density $p_2=q\pi_2$
is square integrable with weight $w$ by Section 1 and the tube bound.
Convolve the parent tail equation in both variables with a nonnegative
smooth compact probability kernel of radius $\epsilon$. Write
$P^\epsilon$ for the result on the tail and
$u_i,Z_i,C_i$ for convolutions of the positive joint measure $p_i$,
its variance flux $v_i p_i$, and mixed flux $\rho s\sqrt{v_i}p_i$.
Here $p_1$ still denotes a measure. Then
$$
 \lambda u_i\le Z_i\le\Lambda u_i,\qquad
 |C_i|\le r(s(t,y)+K\epsilon)\sqrt{u_i Z_i}.
$$
This is Cauchy–Schwarz under the smoothing kernel. Since $r<1$
and $s$ is uniformly positive, replace the right coefficient by
$r' s(t,y)$ with $r'<1$ for sufficiently small radii.

The convolved factor flux is
$\partial_y J_\epsilon(AP)/2-J_\epsilon(bP)
 =A P^\epsilon_y/2+R_\epsilon$
with strip space-time weighted square norm of $R_\epsilon$
bounded by a constant times that of $P$. This follows from the
integrable commutator kernel $K|z||\partial_y J_\epsilon(z)|$
and bounded strip translations. Test as in the parent identity.
Since $-P^\epsilon_x=u_1-u_2$, the principal price and mixed
terms together with factor dissipation have the lower bound
$$
 (u_1-u_2)(Z_1-Z_2)-2P^\epsilon_y(C_1-C_2)
       +s^2|P^\epsilon_y|^2
 \ge c(u_1^2+|P^\epsilon_y|^2)-C u_2^2 .
$$
Indeed keep $u_1 Z_1-2P^\epsilon_y C_1+s^2|P^\epsilon_y|^2$
intact and use Young on the remaining reference terms. All weight
derivatives have bounded relative size on the strip. The errors
with $R_\epsilon$, undifferentiated tail and fluxes are absorbed
by a fraction of this lower bound plus the known square norms of
$P^\epsilon,R_\epsilon,u_2$. For fixed radius the tests are justified
by spatial smoothing, finite polynomial moments and time integration
of the weak equation. The initial strip energy is uniformly bounded
by Section 2. Thus $u_1$ and $P^\epsilon_y$ are uniformly bounded
in weighted strip space-time $L^2$. Weak compactness supplies the
missing density and derivative. All original fluxes now converge
strongly after smoothing, including $\partial_y(AP)$ because $A$
is Lipschitz in the factor.

## 4. Finish

The parent flux error estimate only uses the conditional density of
law two, since the splitting keeps $v_1(p_1-p_2)$ as principal term.
Thus the same small-time absorption, dissipation trace and Grönwall
apply. The fixed-mean cylinder argument is unchanged by domination.
This is one-sided local uniqueness. The reference tube estimate,
uniform ellipticity and the other stated coefficient assumptions
remain additional restrictions. No Lean check is claimed.
