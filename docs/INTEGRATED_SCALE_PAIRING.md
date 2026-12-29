# An integrated alternative to the pointwise scale graph

Use the two product identities and common price density of
[monotone scale graphs](MONOTONE_SCALE_GRAPH.md). Put
$w=q(n_1-n_2)$, $Z=aq(F_1-F_2)$ with $F_i=E_i[U^2\mid X]/n_i$
and retain the signed mixed flux $C$ and source $G$.
In log price $x$ the balance is
$$
 w_t=\tfrac12(Z_{xx}+Z_x)-C_x+G.
$$
This note uses no pointwise sign on $wZ$ and no smooth approximation
of the mixed drift ratio. It instead needs integrated control of
the adverse terms.

## 1. Exact energy of the right tail

Write $Tf(x)=\int_x^\infty f(y)\,dy$, $W=Tw$ and
$\|f\|_e^2=\int e^x f(x)^2\,dx$. Assume $w,Z,C,G$ lie in
$L^2(dt\,e^x dx)$ on closed positive strips, and the product balance
holds in distributions. Then
$$
 \mathcal E(t)=\|W(t)\|_e^2,\qquad
 \mathcal E'=-\int e^x wZ+2\int e^x W(C+TG). \tag{1}
$$
Indeed $\|Tf\|_e\le2\|f\|_e$ by convolution with the one-sided
exponential after multiplication by $e^{x/2}$. Thus
$W_x=-w$ and $W_t=-(Z_x+Z)/2+C+TG$ in distributions. To check
the integration constant, pair the latter equation with a compact
time test. The residual has zero spatial derivative and belongs
after multiplication by $e^{x/2}$ to $H^{-1}(\mathbb R)$.
A nonzero constant would give an exponential outside that space,
as seen by translating a fixed bump to the right.
Consequently $e^{x/2}W$ belongs to $L^2_t H^1_x$ with derivative
in $L^2_t H^{-1}_x$. The Hilbert space chain rule applies.
In particular
$$
 -\langle Z_x,e^xW\rangle-\int e^xWZ
 =\int e^x W_xZ=-\int e^x wZ ,
$$
where the pairing is understood by conjugation or smooth cutoffs.
No derivative of the target or the conditional means is needed.

At a common point start in price and multiplier, $\mathcal E(t)\to0$
if $E_i|U_t-u_0|\to0$ and $\sup_{t\le t_*} E_i U_t^r<\infty$
for some $r>1$, given the scalar Gaussian tails. Indeed
$\|Tw\|_e\le\int e^{y/2}|w(y)|dy$ by Minkowski, and the latter
is at most $\sum_i E_i[e^{X_t/2}|U_t-u_0|]$ by cancellation of
the common marginal. Truncate the exponential, then apply Hölder
and the uniform Gaussian tail bound.

## 2. A time-integrated sufficient condition

For example, let $G=\gamma(t,x)w$ with spatially Lipschitz
$\gamma$ and integrable $\|\gamma\|_\infty+\|\gamma_x\|_\infty$
in time. Then $TG=\gamma W+T(\gamma_x W)$, so the source in (1)
costs at most $(2\|\gamma\|_\infty+4\|\gamma_x\|_\infty)\mathcal E$.
More generally this step only needs the corresponding one-sided
energy bound. Assume for every $t$ and some $s_j\downarrow0$
(common trace dates) that
$$
 \liminf_{j\to\infty}\int_{s_j}^t\!\int e^x
             (wZ-2WC)\,dx\,du
 \ge -\int_0^t k(u)\mathcal E(u)\,du \tag{2}
$$
with $k\ge0$ integrable. Integrating (1) and sending $j$ to
infinity gives $\mathcal E=0$ by integral Grönwall.
Thus $w=0$, and the retained fixed-mean uniqueness theorem gives
equality on trajectory space separately. In particular for $C=0$
it suffices that the accumulated weighted pairing of the two
differences be nonnegative, even if it is negative on parts of
space or on individual dates. The trace and source assumptions
make (2) meaningful without a uniform strip norm down to zero.

## 3. A spatial check for mixed fluxes

If $C=\xi w$ and $\xi$ is bounded and spatially Lipschitz on
positive strips, then $2\int e^x WC=\int e^x(\xi+\xi_x)W^2$.
Thus an integrable upper bound on $\xi+\xi_x$ suffices for that
term. One can allow locally Lipschitz $\xi$ with the same upper
bound provided the integration by parts is justified, for example
by $\int e^x(|\xi|+|\xi_x|)W^2<\infty$ at almost every date.
In the affine square-root case
$\xi=\sqrt a\,\gamma_2/(\sqrt{n_1}+\sqrt{n_2})$.
The upper bound is not automatic near vanishing means.

Alternatively without differentiating the mixed flux, if
$\int e^x wZ\ge c(t)\|w\|_e^2$ and
$\|C\|_e\le B(t)\|w\|_e$ with $c>0$ and $B^2/c$ integrable,
Young gives (2). In all cases the pointwise graph is replaced
by an additional integrated hypothesis, not derived here.

## 4. Checking the weight

On a positive strip $\sup_{t,x} e^x q(t,x)<\infty$ by the scalar
Gaussian estimate. Therefore
$\int e^x q^2 F_i^2\le\|e^x q\|_\infty E_i[F_i(X)^2]$,
and the conditional interpolation of
[rough scale duality](ROUGH_SCALE_DUALITY.md) bounds the latter
expectation by
$(E_i U^k)^{2/(k-1)}(E_i U^{-2/(k-3)})^{(k-3)/(k-1)}$
for $k>3$. The same control covers $n_i\le F_i$.
For bounded affine source coefficients and bounded square-root
mixed coefficients it covers $G,C$ as well by Jensen.
The product identities still need justification for the laws
under study. No Lean verification is claimed.
