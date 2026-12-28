# Small nonzero covariance with an unbounded price multiplier

This extends [moving-scale comparison](MOVING_PRICE_WEIGHT.md).
The result concerns the full calibrated equation from a price atom.
The correlation threshold is existential and depends on the uniform
bounds below. In particular it need not approach one.

The [price-dependent extension](PRICE_FEEDBACK.md) replaces autonomy by price regularity and uses an exponential factor moment.

## Data

Use (H), $X_0=x_0$, the same initial factor law, and positive levels
$Y$ with multiplier $V=Y$ after common scaling. As in the preceding
note a fixed monotone change of the original factor can be used if
the transformed equation satisfies these hypotheses. Assume

* Autonomous Borel factor coefficients $b(t,y)$ and variance
  $d(t,y)=g(t,y)y$, with $g$ bounded above and bounded away from zero,
  uniformly Lipschitz in $\log y$. The drift is uniformly Lipschitz
  in $y$ with bounded boundary value. Assume $g-2b\le-c+C y$ for
  constants $c>0,C\ge0$.
* Both solutions satisfy $\sup_t E(Y_t^{-p}+Y_t^2)<\infty$ for some
  $p>1$. The correlation $\rho(t,x,y)$ is Borel and has sup norm plus
  uniform Lipschitz constant in $\log y$ at most $\varepsilon$.
* The scale $B(t,x)\ge b_*>0$ is locally Lipschitz up to time zero
  with bounded logarithmic derivatives. Uniformly in time,
  $B(t,x)/B(t,z)\le C(1+|x-z|)^k$ for some finite $C,k$.
* For **one reference solution**, the law $P_2$ of $v=Y/B$ given
  price obeys the strict signed logarithmic test of the preceding note
  with uniform margin $\delta>0$. Also
  $E_{P_2}(v^{-\alpha}+v^s)\le K$ uniformly, for some $\alpha>0,s>1$.
  No such conditional estimates are assumed on the competing solution.

For sufficiently small $\varepsilon$ the path laws agree. These
additional hypotheses have not been deduced from HLC. A scale with
polynomial ratios replaces the share-measure identity, which need
not hold with correlation.

## Price reserve after the power perturbation

Write $P_i$ for conditional level laws, $m,n$ for the means of $v$
under the first and second laws, $S=n-m$, and $d_0,e_0$ for the
ordinary and tilted CDF differences in $v$. Let $G_i$ denote the
tilted CDFs. The reference assumptions bound $n$ above and away from
zero. Choose $\eta>0$ sufficiently small, in particular
$\eta<\min(p-1,1,2\alpha,2(s-1))$. Set
$$
 W(v)=\begin{cases}v^{-2-\eta}&v<1,\\v^\eta&v\ge1,\end{cases}
 \quad w=B^\eta W(y/B),\quad
 E=\int Wv d_0^2,\quad P_*=\int W d_0 e_0 .
$$
The [signed perturbation proof](SIGNED_TAIL.md) gives
$mP_*\ge c_0(E+S^2)$. In that proof only the exponential bounds
on the two reference profiles are needed for uniformity of the
secant estimate. They hold with rates $\alpha,s-1$ here. The other
section needs only pointwise finiteness of the integrals and vanishing
endpoint terms. Its inverse moment of order $p$ and second moment
are finite almost everywhere by disintegration. No spatial or time
tests from the ancient argument are used.

We need $\int_0^1 W e_0^2\le C P_*$. For $m$ bounded below by
a fixed small threshold, use $m e_0=v d_0-J+SG_2$ on the lower
interval, $J(v)=\int_0^v d_0$. Then
$\int_0^1 W (v d_0-J)^2\le C E$ by the lower Hardy estimate in
[the cutoff note](TAIL_CUTOFF.md), and $\int_0^1 W G_2^2\le C$
by the reference moment. This proves the bound there.
Otherwise choose the threshold so $8m<1$ and
$P_2(v\le8m)\le K(8m)^\alpha\le1/4$. On $[4m,8m]$ Markov's
inequality gives $P_1(v\le z)\ge3/4$, so $E\ge c_\eta m^{-\eta}$.
Since $G_1(v)\le\min(1,v/m)$,
$\int_0^1 W G_1^2\le C_\eta m^{-1-\eta}$ by splitting at $m$.
This proves the claim without a conditional lower bound on $m$.

Use physical cumulatives $F=q d_0$, $J_{\rm pr}=a q e_0$ evaluated
at $y/B$, where $q$ is the price density. Thus
$$
 P=\int w FJ_{\rm pr}\,dy=a q^2 B^{1+\eta}P_*,\qquad
 \int_{y<B}wJ_{\rm pr}^2\,dy\le C P .
$$
Since $w=y^\eta$ above $B$, the price derivative error is at most
$C\sqrt P\|\sqrt w U\|_2$ as before, where
$U=RF$, $R=(1+\partial_x)^{-1}$.

## Mixed flux as a functional of the factor test

At fixed $t,x$ write $\mu_i=q P_i$ transported back to physical
levels, $M_1=Bm,M_2=Bn$, and
$h=\rho\sqrt{ag}$. The mixed signed measure is
$$
 L=\frac{hy}{\sqrt{M_1}}\,\partial_y F+
 hy(M_1^{-1/2}-M_2^{-1/2})\mu_2 .
$$
For a compact test $\phi$ on positive levels put
$$
 N(\phi)^2=\int_0^\infty \frac{|\phi|^2+|y\phi_y|^2}{w}\,\frac{dy}{y}.
$$
We claim $|\int\phi\,dL|\le C\varepsilon\sqrt P\,N(\phi)$.
Indeed integration by parts on the first term uses
$|h|+|yh_y|\le C\varepsilon$ and
$\int wyF^2/M_1=q^2 B^{1+\eta} E/m$.
For the second, the one-dimensional Sobolev bound in $\log y$
gives $\sup|\phi|/\sqrt w\le C N(\phi)$ since
$|y w_y/w|\le 2+\eta$. Also $\int v\sqrt W\,dP_2\le C$ by the
two reference moments. The remaining scalar is bounded using
$$
 n|m^{-1/2}-n^{-1/2}|=
 \frac{|S|}{\sqrt m}\frac{\sqrt n}{\sqrt m+\sqrt n}.
$$
This gives $C\varepsilon q B^{(1+\eta)/2}|S|N(\phi)/\sqrt m$,
as required by ellipticity of $a$.

The mixed term of $2U_t$ is $2(I-R)L$. For the price pairing
with measure $e^x dx$, $R^\dagger f(x)=\int_x^\infty f(z)\,dz$.
This operator is bounded in the integrated test norm
$\int e^x N(\phi)^2 dx$. Indeed conjugation by $e^{x/2}/\sqrt w$
bounds its scalar kernel by $C e^{-(z-x)/2}(1+z-x)^{k(1+\eta)}$
for $z\ge x$, using $w=\max(y^\eta,B^{2+2\eta}y^{-2-\eta})$.
Apply Young also to $y\phi_y$, which commutes with the integral.
Consequently the mixed contribution with $\phi=wU$ is bounded by
$$
 C\varepsilon\left(\iint e^x P\,dx\,dt\right)^{1/2}
 \left(\iiint e^x (y|Z_y|^2+Z^2/y)\,dy\,dx\,dt\right)^{1/2},
 \qquad Z=\sqrt w U .
$$
This follows by the product rule and the same log slope bound.
It applies initially with cutoffs as detailed below.

## Factor sign and passage to the limit

Let $\theta=y\partial_y\log\sqrt w$ equal $-1-\eta/2$ below
the interface and $\eta/2$ above. The weak factor integrand is
$$
 -d Z_y^2+(g\theta^2+2b\theta)Z^2/y-2bZZ_y .
$$
After integrating the last term the derivative of $b$ costs at most
$C Z^2$. No interface term remains since $Z$ is continuous across
the interface in the radial Sobolev sense. Below $B$ the singular
coefficient is at most $-c/2+C'y$ for small $\eta$, by the inward
condition. Above $B$, $1/y\le1/b_*$. We thus retain
$c_1\int (y|Z_y|^2+Z^2/y)$ at cost $C\int Z^2$.
The time derivative of $w$ also costs only $C\int Z^2$.

Here are details justifying absorption with a nonlocal price operator.
The [critical-weight localization](CRITICAL_WEIGHT.md) applies on
compact strips. Local factor marginal $L^2$ follows by independent
copies as there. The term $L$ after the price operator is a spatial
dual functional by the test bound. In fact $\iint e^x P<\infty$
follows before any energy estimate from absolute integrability of
$e^x wFJ_{\rm pr}$. Use $|J_{\rm pr}|\le Cq$,
$\int |F|dx\le C\min(y^p,y^{-2})$ by mass cancellation and
the Gaussian price bound with arbitrary polynomial weights.
At zero $p-2-\eta>-1$ and at infinity $\eta-2<-1$.
These estimates also justify the distributional convolution, or use
the original mixed measures directly on compact factor strips since
their absolute masses integrated in price are bounded by
$C E\sqrt{M_i}$ with the expectation under the price law.

The one-sided price convolution alone suffices for $U$. For any
fixed polynomial weight $(1+|x|)^j$,
$$
 \int e^x (1+|x|)^j U^2 dx\le
 C_j\left(\int e^{x/2}(1+|x|)^{j/2}|F|\,dx\right)^2
$$
by the exponential kernel and Young from measures to $L^2$.
The right side is $O(y^{2p'})$ near zero for any $1+\eta/2<p'<p$
and $O(y^{-d'})$ at infinity for some $d'>1+\eta$, by Holder.
Thus $\int e^x Z^2 dx$ tends to zero at zero and is integrable
at infinity. The factor cutoff errors vanish as in the critical note.

More precisely insert squared price and factor cutoffs in the test
$wU$. The integrated squared test norm before the adjoint is bounded
by a constant times the cutoff factor dissipation plus the integral
of $e^x y|\chi_y|^2 Z^2$ for the factor cutoff $\chi$.
This follows by differentiating the squared cutoff. Use the **full**
finite price integral in the first factor of the mixed bound.
Young's inequality absorbs part of the cutoff factor dissipation
and leaves $C\varepsilon^2\iint e^x P$. Remove the price cutoff
first, then the factor cutoff. The price derivative term involving
$w_x$ is absolutely integrable by the lower flux estimate and the
bound on $Z$. The derivative of the price cutoff itself is removed
on each fixed factor strip. No positivity is needed on truncated
factor intervals. After both limits the full price reserve is available.
Use a quarter of it for the moving-weight derivative and take
$\varepsilon$ small enough to absorb the residual covariance cost.
The remaining estimate is Gronwall with zero initial trace.
This proves equality of all joint marginals.

## Linear comparison and path laws

For the common denominator restart use $w=y^{-2-\eta}$ on the
entire half-line. The price flux is now the lower primitive expression
$J_{\rm pr}=(a/M_1)(yF-\int_0^y F)$. Put $z=\log y$ and
$j(z)=y^{-1-\eta/2}\int_0^y F$. The conjugated difference is
$y^{-\eta/2}F=j'+(1+\eta/2)j$. Direct integration gives
$$
 \int w F J_{\rm pr}=\frac{a}{M_1}
 \int_{\mathbb R}[j'^2+(1+\eta/2)(\eta/2)j^2]\,dz .
$$
The boundary terms vanish since $F$ is bounded at infinity and
$O(y^p)$ near zero at almost every section by domination. This
controls $\int wyF^2/M_1$ with a constant depending on $\eta$.
The mixed measure now has only its first term. The factor sign holds
on the entire half-line with negative slope $\theta=-1-\eta/2$.
The same proof therefore works after possibly decreasing the allowed
correlation. At infinity $|F|\le Cq$ suffices for the linear weighted
estimates. The common initial law at each restart follows inductively
by bounded past cylinder weighting, so the path laws agree.

The scalar algebra in MovingCorrelation is separate from the analytical
PDE and trace arguments. In particular this still requires a uniform
reference shape condition and small correlation in a log derivative
norm. It does not settle the six applications under HLC alone.
