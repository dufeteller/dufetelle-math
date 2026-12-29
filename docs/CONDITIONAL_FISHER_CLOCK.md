# From conditional Fisher bounds to time regularity by calibrated cancellation

Use the joint point start and bounded elliptic coefficient hypotheses of
[one-sided entrance](ONE_SIDED_TUBE_ENTRANCE.md), including factor
Hölder exponent $\alpha>0$. Here are sufficient spatial hypotheses
on one reference law, with no time regularity of its conditional profiles.
Write $R=(1+(x-x_0)^2/t)^{1/2}$, $\pi$ for its conditional density
and $m(t,x)=\pi(y)$ for its conditional factor mean.

* Assume the price density is positive and essentially comparable to
itself on $|l-x|\le c\sqrt t/R$ at fixed time, with uniform constants.
The scalar Gaussian with variance proportional to time satisfies this.
* Suppose uniformly almost everywhere
$$
 t\int (|\partial_x\sqrt\pi|^2+|\partial_y\sqrt\pi|^2)dy\le C,
 \qquad \pi(|y-m|^6)\le Ct^3 .
$$
Use weak spatial derivatives, and locally integrable conditional
first moments in price at fixed times. The Fisher control here is
conditional and uniform, much stronger than a space-time integral.

Then the nonlinear path laws agree through $T$. No temporal Fisher
estimate, mean velocity bound or time derivative of the target
is required.

## 1. Spatial control and compactness

At each regular time $\sqrt\pi$ has an $L^2_y$-Lipschitz version in
price with constant $C/\sqrt t$, hence the same bound in total
variation for $\pi$. The conditional mean is uniformly Lipschitz:
for nearby prices with means $m_1,m_2$, factor the density
difference into the sum and difference of square roots and subtract
$m_1$ from the integrand. This gives
$|m_1-m_2|\le C|x_1-x_2|(\sqrt t+|m_1-m_2|)/\sqrt t$.
Absorb for sufficiently close prices and chain. Averaging against
the price law and using bounded SDE moments gives
$|m-y_0|\le C\sqrt t R$.

The profiles $\sqrt t\,\pi(t,x,m+\sqrt t z)$ are uniformly bounded
in supremum norm by one-dimensional Sobolev on their square roots.
Their square roots are uniformly Hölder of exponent $1/2$ by
Cauchy–Schwarz. The sixth moment gives uniform tail control in
$H=L^2((1+z^2)^2dz)$ by multiplying the density by its supremum.
Thus the profiles are relatively compact in $H$. In particular the
polynomial moment input of [two-weight entrance](TWO_WEIGHT_EXACT_ENTRANCE.md)
holds with exponent four. These estimates extend to all prices at
regular times by continuity and the moment bound.

## 2. Time modulus on a price-dependent clock

Fix $(t,x)$ and put $L=R+t^{\alpha/2}R^2$. Consider dates
$u\in[t/2,t]$. Choose a fixed smooth nonnegative price bump $\chi$
at $x$ of radius $h=\delta\sqrt t/R$, obtained by rescaling a
fixed bump positive on the middle half. Here $\delta$ is small
enough for price comparability throughout that time interval.
Let $f$ be a smooth factor test with
$\|f\|_\infty+\sqrt t\|f'\|_\infty+t\|f''\|_\infty\le1$.
Set $M(u)=E[\chi(X_u)]$ and $B(u)=E[\chi(X_u)f(Y_u)]/M(u)$.
The scalar time change confinement argument of
[future averaging](FUTURE_CONDITIONAL_AVERAGING.md) gives a positive
lower bound for $M$ on this fixed interval (it need not be uniform
in the base point). Both expectations are absolutely continuous.
Spatial continuity implies $|B(u)-\pi_{u,x}(f)|\le C\delta/R$.

Apply the quotient rule using the SDE. The price second and first
derivatives of $\chi$ occur only in
$$
 \frac1{2M}\int q_u(l)a(u,l)(\chi''-\chi')
 \left[\pi_{u,l}(V f)/n(u,l)-B(u)\right]dl .
$$
The bracket is bounded by $C(\delta/R+t^{\alpha/2})$:
the first term comes from the spatial variation of the conditional
test and the second from the centered covariance of $V$ and $f$
using the conditional moment and the Hölder modulus.
Price comparability gives $\int q|\chi^{(j)}|/M\le C h^{-j}$
for $j=1,2$. The mixed term costs $C/(h\sqrt t)$ and the
factor generator costs $C_T/t$. Thus
$$
 |B'(u)|\le C_{\delta,T} L/t.
$$
For $0<\nu<1/2$ it follows that the conditional test changes by
at most $C\delta+C_{\delta,T}\nu$ on $[t-\nu t/L,t]$.
First choose $\delta$ small, then $\nu$ small. The bounds hold
at regular dates using a countable dense class of bumps and tests
and approximation. This gives a uniform weak modulus in factor
coordinates centered at the base mean and scaled by $\sqrt t$.
It also holds if price changes by at most $\nu\sqrt t$ by Step 1.

For clarity the centers in this comparison cannot escape in scaled
units. A smooth test equal to one on a large fixed interval about
the base mean has base probability near one by the sixth moment.
The weak modulus gives at least half that mass at nearby points,
so their means are within a bounded number of scaled units by the
same sixth moment. Compactness from Step 1 now holds also in the
base coordinates at these points, since the translations are bounded
and the scale ratios lie in a compact positive interval. A subsequence
contradiction upgrades the weak modulus to uniform $H$ continuity
in base coordinates as $\nu\downarrow0$.

## 3. Average without differentiating the centers

Average the actual conditional densities over past dates of width
$\nu t/L$ and prices of width $\nu\sqrt t$ using a smooth product
probability kernel compactly supported inside these windows.
Call the resulting density $p_*$. At the same time average the
probability floors $t^{-1/2}g((y-m(u,l))/\sqrt t)$ over the same
windows, with $g(z)$ proportional to $(1+z^2)^{-2}$, calling the
result $g_*$. In the base coordinate the floors are uniformly
comparable to $g$ by the bounded center shifts. Convolve $p_*$
in factor with a smooth compact probability kernel of width
$\epsilon\sqrt t$ to get $p_{**}$. Uniform compactness and Step 2
give arbitrarily small $H$ error in base coordinates by choosing
$\nu,\epsilon$ small. Set $r=(1-\eta)p_{**}+\eta g_*$.
Then $\int(\pi-r)^2/r$ is arbitrarily small by choosing $\eta$
small and the preceding errors at most $\eta$, exactly as in
[moving profiles](MOVING_CONDITIONAL_PROFILES.md).

Here are the derivative details. The window lengths have relative
price derivatives $O(1/\sqrt t)$ and relative time derivatives
$O(1/t)$ by the formula for $L$. Differentiated averaging kernels
are bounded by a constant times normalized box indicators times
$1/\sqrt t$ in price or $L/t$ in time. The centers inside the
integrals are evaluated at integration variables and never differentiated.
The factor convolution and its scaled derivatives are bounded in
base coordinates by $C_\epsilon(1+|z|)^{-6}$ from the sixth moment
on each shifted profile: the kernel samples only a bounded interval
around $z$. The averaged floor and its scaled derivatives are
bounded by $C g(z)$; differentiating its explicit scale costs
$O(1/t)$ since $|zg'(z)|\le Cg(z)$. Dividing by the floor gives
$$
 |\nabla\log r|\le C/\sqrt t,\qquad
 |\partial_t\log r|\le C L/t .
$$
The required polynomial bound on $1/r$ follows from the center
bound; bounded scaled densities give the lower bound on strips.
All comparisons needed only at regular base points extend to
the smoothed weight by continuity.

## 4. Critical closure

For any $0<\sigma<2\kappa$ with $\kappa$ allowed in the two-weight
entrance estimate, $R\le C t^{-\sigma}+C t^\sigma R^2$.
Thus the [critical weight criterion](CRITICAL_WEIGHT_RESETS.md)
holds with no resets, $A=C(1+t^{-\sigma})$ and
$B=C(t^\sigma+t^{\alpha/2})$. Its logarithmic average vanishes.
This proves joint equality and then path equality.

The improvement is the temporal cancellation in Step 2. The uniform
conditional spatial Fisher, centered moment and scalar comparability
assumptions have not been derived under (H), (L), (C). This is an
analytical proof without Lean verification.
