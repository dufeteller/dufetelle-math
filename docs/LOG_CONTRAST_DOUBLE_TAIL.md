# A logarithmic contrast criterion by double cumulation

Use the SDE and common price density assumptions of the
[vector tail theorem](FACTOR_SOBOLEV_PRICE_TAIL.md), including the
integrated weighted square density bound. Allow $s(t,y)$ bounded,
uniformly positive and uniformly Lipschitz in $y$. Replace the small
Sobolev perturbation and correlation assumptions by the following.

After cancelling a positive price-time prefactor, let
$V=1+\theta(t,x)H(y)$ with $0\le\theta\le R-1$ measurable,
$H$ a smooth increasing CDF, $w=H'>0$ bounded with $|w'|\le K w$.
For example take the logistic CDF. Assume
$$
 \boxed{\quad \tfrac12\log R+\|\rho\|_\infty^2<1.\quad}
$$
Then the nonlinear laws agree on continuous path space. In particular
at zero correlation any ratio strictly below $e^2$ is allowed.
Reflection of the factor covers decreasing profiles. No differentiability
in price of the normalized multiplier is used.

## 1. Exact cancellation at each price

Use $p_i=q\pi_i$, $d=p_1-p_2$, $n_i=\pi_i(V)$ and put
$D(y)=d((-\infty,y])$. Write $J(y)=\int_{-\infty}^y V'D$,
$J_*=J(\infty)$, with primes in the factor variable. The CDF of
$V\pi_2/n_2$ is denoted by $F$. The price diffusion flux difference
after factor cumulation is exactly
$$
 Z_c=(a/n_1)(VD-J+FJ_*).
$$
Indeed $d(V)=-J_*$ because $d$ has mass zero. For each threshold $z$
replace $F$ by the step at $z$. Then
$$
 \int V'D(-J+1_{y\ge z}J_*)dy
 =\tfrac12(J_*-J(z))^2-\tfrac12 J(z)^2.
$$
Average over $dF(z)$ and apply
$J(z)^2\le\log R\int VV'D^2$ by Cauchy–Schwarz.
Dividing by $\theta$ gives
$$
 \int wD Z_c\ge(1-\tfrac12\log R)\int w(aV/n_1)D^2 .
$$
For $\theta=0$ this holds directly. The common shape ensures that the
weight is independent of time and price.

## 2. Double primitive and mixed flux

Let $P=\int_x^\infty D(t,l,y)dl$, $A=s^2$, $v=aV/n_1$.
With $C$ the original mixed flux difference (including $s$),
$$
 P_t=-(\partial_x+1)Z_c/2+C+
 \partial_y(A P_y)/2-bP_y .
$$
This follows by testing against price and factor primitives of compact
tests, bounded with bounded derivatives. Here $P_y$ is initially a
measure and $D_y=d$. The mixed term decomposes as
$$
 C=c D_y+B\pi_2,\quad c=\rho s\sqrt v,\quad
 B=\rho s\sqrt{aV}\,q(n_1^{-1/2}-n_2^{-1/2}).
$$
At each price $|B|\le K_1\|D\|_{L^2(w)}$ by the identity for $J_*$.
Constants below may depend on coefficient bounds.

Use the measure $e^x w(y)dx\,dy$ for all unmarked norms and pairings.
In the derivative of $E=\|P\|^2$, the price term is $-\langle D,Z_c\rangle$.
The factor diffusion gives $-\|sP_y\|^2$ plus an error bounded by
$K_1\|P\|\|P_y\|$ including the drift. Integration by parts in
$2\langle P,cD_y\rangle$ gives $-2\langle P_y,cD\rangle$
plus an error bounded by $K_1\|P\|\|D\|$ since $c_y$ is bounded.
For the probability term use at each price
$$
 \sup_y w|P|\le K_2\|P\|_{L^2(w)}^{1/2}
 (\|P_y\|_{L^2(w)}+\|P\|_{L^2(w)})^{1/2}
$$
by one-dimensional Sobolev applied to $\sqrt w P$.
Thus its cost is at most $\epsilon(\|D\|^2+\|P_y\|^2)+K_\epsilon E$
by Young. The leading quadratic form in $\sqrt v D,sP_y$ is strictly
coercive by the boxed condition. Absorbing errors yields $E'\le K_3 E$.

## 3. Regularity details

$D,Z_c$ are bounded by a constant times $q$ and $P$ has finite
space-time norm by the price tail bound. The representation as a
difference of expectations of products of two indicators gives
continuity in the energy norm and zero initial trace. Indeed the
price indicator has squared distance $|e^{X_t}-e^{X_u}|$ and the
factor indicator has squared distance $|H(Y_t)-H(Y_u)|$.
Bounded price volatility gives uniform exponential moments.

For the energy calculation first convolve in $y$ with smooth compact
probability kernels $J_\delta$ of radius $\delta\le1$. Translation
by distance at most one is bounded in the weighted norm because
$|(\log w)'|$ is bounded. For any uniformly bounded Lipschitz $f$,
$J_\delta(fP_y)-f(J_\delta P)_y$ is bounded in norm by a constant
times $\|P\|$, by integration by parts against the kernel difference
(as in the [state-dependent proof](STATE_DEPENDENT_FACTOR_TAIL.md)).
It converges to zero by smooth density. Write $C=\partial_y(cD)-c_yD+B\pi_2$.
The last term acts boundedly on weighted factor $H^1$ tests paired
with weight $w$, with norm at most a constant times $\|D\|_{L^2(w)}$,
also after convolution by the same translation estimate.
The smoothed energy identity follows by the price strip chain rule.
Ellipticity and Young give a uniform space-time bound for
$(J_\delta P)_y$ using the known norms of $P,D,Z_c$ and the preceding
bounds, spending at most half the factor dissipation. Weak compactness
then gives $P_y$ in the weighted space. Convolution now converges
strongly in factor $H^1$ for $P$, and in its dual for $C$ (equivalently
move the mollifier onto $wP$). This proves the unsmoothed identity.
Grönwall gives $P=0$, hence equality of joint laws by mixed differentiation.

## 4. Linear restart with no contrast bound

For the past-event argument of the vector tail theorem, price masses
need no longer match. Use its single price tail $U=Td$ for the weighted
difference, now with fixed common mean. Set $R_\lambda=(\lambda^2-\partial_{yy})^{-1}$,
$f=R_\lambda U$, $g=R_\lambda d$ and use the corresponding negative
norm $(u,u)_\lambda=\int uR_\lambda u$. For fixed $\lambda\ge1$
it is equivalent to the previous negative norm. The same mollifier
proof as for state-dependent diffusion applies, replacing the first
factor contribution there by $\lambda^2(U,AU)_\lambda$.
All following factor integrals are unweighted in $y$ and integrated
in price with $e^x dx$. The energy is $E_\lambda=\int(\lambda^2 f^2+f_y^2)$.

The price dissipation is exactly
$\int v(\lambda^2g^2+g_y^2)+v_ygg_y$ with the last term inside
the integral. Its error costs $O(1/\lambda)\int(\lambda^2g^2+g_y^2)$.
The factor contribution is bounded above by
$-\int A f_{yy}^2+K_\lambda E_\lambda$ up to an arbitrarily small
fraction of $\int f_{yy}^2$, by expanding $U=\lambda^2f-f_{yy}$
and using bounded multiplication on the negative space. The drift
obeys the same error bound by pairing $f_y$ with $bU$.
The mixed pairing before the factor $-2$ equals
$$
 \int f_y c d=\int c f_{yy}g_y+\int(c_y f_y g_y+\lambda^2 c f_y g).
$$
The second integral costs an arbitrarily small fraction of the price
dissipation plus $K_\lambda E_\lambda$. Since $|\rho|<1$ uniformly,
the leading mixed term is absorbed by $\int A f_{yy}^2+v g_y^2$
integrated over both variables. Choose $\lambda$ large first, then
the error fractions small. Thus $E_\lambda'\le K_\lambda E_\lambda$.
Restarting from zero weighted difference and inducting over cylinder
times proves path uniqueness.

This is a restricted analytical theorem. Neither general profiles
nor degenerate factor diffusion are covered. No Lean verification is claimed.
