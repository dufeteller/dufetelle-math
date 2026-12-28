# Direct cumulative comparison from a price atom

This is a sufficient nonlinear path-law uniqueness theorem for the
calibrated equation itself. It does not use a Liouville implication
or a regularity assumption on a reference conditional law.

The [positive-factor extension](RADIAL_COMPARISON.md) treats a degenerate square-root diffusion with these bounded multiplier classes.

## Statement

On a finite horizon use log price and a real factor. Write $d=\eta^2$,
$A_i=aV/M_i$, $M_i=E_i[V\mid X=x]$ and $c_i=\rho\sqrt{d A_i}$.
The price drift is $-A_i/2$, factor drift $b$, and covariance $c_i$.
Take the full bounded, positive uniformly elliptic target of (H),
measurable in time and uniformly Lipschitz in price. Assume additionally

* $b,d$ are bounded and uniformly Lipschitz in both spatial variables,
  $d$ is bounded below by a positive constant, and $|\rho|\le\kappa<1$
  with $\rho$ uniformly Lipschitz in the factor. All are Borel.
* Up to any common positive time-price scaling,
  $V=\alpha(t,x)+\beta(t,x)W(y)$ with nonnegative Borel coefficients
  normalized to $\alpha+\beta=1$. The fixed increasing profile maps
  the line onto $(1,D)$, $1<D\le42$. It is continuously differentiable,
  $w=(\log W)'$ is positive with bounded logarithmic derivative and
  comparable to $\exp(-c|y|)$ for some $c>0$.
  One example is $W(y)=1+(D-1)/(1+e^{-y})$.

Then any two calibrated weak solutions from $X_0=x_0$ and the same
initial factor law have identical joint laws at every time and identical
path laws. The assertion is conditional on existence. It needs no
lower bound on the initial spread, even in the factor. The same proof
applies after reflection of the real factor. The additional assumptions
exclude the general unbounded and degenerate cases of the article.

## Cumulative equation and initial trace

Calibration gives the same price marginal by the scalar target equation
(uniqueness by the Lipschitz scalar SDE and superposition, or by the
prescribed calibration). Both the price and the factor marginals have
space-time square integrable densities. Indeed for either coordinate
take independent copies and their difference $Z$. Its bracket rate is
bounded below and its drift bounded. Tanaka's formula bounds expected
local times uniformly in the level by a constant times
$E|Z_T-Z_0|+T$, finite by bounded coefficients. The difference of
absolute values in that formula is integrable even without a moment of
$Z_0$. Occupation against a mollifier convolved with its reflection
bounds the time integral of the squared norm of the mollified marginal.
Weak compactness proves the assertion. Write $q$ for the price density.

At fixed time and price take factor measures per unit price $p_i$ of
mass $q$, and write $F$ for the cumulative of $p_1-p_2$, $J$ for that
of $A_1p_1-A_2p_2$, $C$ for that of $c_1p_1-c_2p_2$.
All are bounded by a constant times $q$. In distributions
$$
 2F_t=(\partial_{xx}+\partial_x)J+
 \partial_y(d F_y)-2b F_y+2\partial_x\partial_y C .
$$
Here $F_y=p_1-p_2$. This follows by testing the joint equations with
upper primitives of compact tests, using bounded cutoffs at infinity.
In particular $C$ can be changed by a constant in the factor.

Let $R=(\partial_x+\lambda)^{-1}$ be convolution with
$1_{x>0}e^{-\lambda x}$ and $D_x=\partial_xR=I-\lambda R$.
Put $U=RF$. Then $U_x=F-\lambda U$ and $U_y=R(p_1-p_2)$.
Disintegrating over the factor marginal, convolution of an arbitrary
conditional price law has price $L^2$ norm at most $(2\lambda)^{-1/2}$.
Thus $U_y$ is in unweighted space-time $L^2$. For $m=b,d$,
$$
 R(m F_y)=m U_y-R(m_x U_y).
$$
Indeed $(\partial_x+\lambda)U_y=F_y$ is locally a measure. The
distributional product rule follows by smoothing $m$ in price and
passing by uniform approximation and bounded convergence against
$U_y$. The resulting equation is
$$
 2U_t=\partial_x J+(1-\lambda)D_xJ+
 \partial_y[dU_y-R(d_x U_y)+2D_x C]-2bU_y+2R(b_xU_y).
$$

Use the real factor space $\mathcal H=L^2(w\,dy)$, with
$L=\int w=\log D$, $P_0 f=\int wf\,dy$ viewed as a constant function,
and $B=I-\epsilon P_0$, $\epsilon=(127/20+L)^{-1}$.
The norm given by $B$ is equivalent to the original norm.
The last equation puts $U_t$ in the dual of the weighted first-order
Sobolev space with pivot $L^2(dx;\mathcal H)$ since $|w'|\le Cw$.
More explicitly, a factor divergence pairs with a test $\phi$ as
$-\int w\,{\rm flux}\,(\phi_y+(w'/w)\phi)$.
The map $B$ acts boundedly on this Sobolev space and is self-adjoint
on the pivot. The Hilbert triple energy identity thus applies to $BU$
as test (equivalently apply it to $B^{1/2}U$). The continuous trace
is zero by the weak equation up to the initial date and equality of
the initial measures, testing first against compact functions and
using the adjoint price convolution. This also follows directly by
weak convergence of the two laws, since the adjoint cumulative test
is bounded continuous. No initial density is used.

## A uniform split in the factor variable

Change variable to $v=W(y)$, identifying $\mathcal H$ with
$L^2((1,D),dv/v)$. In this paragraph all norms are in this space.
By integration of indicators,
$$
 J=\frac a{M_1}\left[\alpha F+\beta\left(
 vF-\int_1^v F(s)\,ds+G_2(v)\int_1^D F(s)\,ds\right)\right],
$$
where $G_2$ is the CDF of the second factor law tilted by the **full**
normalized multiplier $\alpha+\beta W$. Indeed the mean difference
times $q$ is $-\beta\int F$. At $q=0$ set $F=0$ and use any CDF.
The [two-moment determinant proof](LEVEL_DETERMINANT.md) bounds the
pairing with $B$ for every cut and every input in the level space.
Averaging with this $G_2$ and using positivity for the identity part
gives $\langle F,BJ\rangle\ge c_0\|F\|^2$ with a uniform $c_0>0$,
also for arbitrary input with the coefficients held fixed.

More precisely $BJ=A_1 F+K F$ where $K$ belongs to a norm precompact
family of compact operators. The integral operator is Hilbert-Schmidt,
the CDF term has rank one with monotone bounded profiles precompact
in $L^2$ by Helly and dominated convergence, and the rank correction
uses only a compact set of bounded scalar coefficients and these
operators. Also $\|J\|\le C\|F\|$.
For any $\xi>0$ choose a fixed finite dimensional orthogonal
projection $P$ with smooth compactly supported basis in $y$, so that
$$
 \|(I-P)K\|+\|K(I-P)\|+\|(I-P)A_1P\|\le\xi
$$
uniformly. Indeed the equal mesh step projections in $v$ converge
strongly to identity, giving the first two bounds by compactness.
The last follows from uniform oscillation of the affine functions
on mesh intervals. Approximate a basis for a fixed sufficiently fine
mesh by smooth compact functions and orthonormalize to approximate
that projection in operator norm. Put $f=PF$, $h=(I-P)F$. Expanding
the pairing and using the reserve on $f$ gives
$$
 \langle F,BJ\rangle\ge c_0\|f\|^2+\|\sqrt{A_1}h\|^2-4\xi\|F\|^2 .
$$
Keeping the actual coefficient on $h$ is important for correlation.

## Mixed flux and energy

Up to an additive constant in the factor,
$$
 C=c_1F-\int_0^y (\partial_y c_1)(z)F(z)\,dz+C_*,
 \qquad C_*=\int_{(-\infty,y]}(c_1-c_2)\,dp_2 .
$$
The integral anchored at zero has norm and factor derivative norm
bounded by $C\|F\|$. On either half-line this is Young's inequality
with kernel $1_{s>0}e^{-cs/2}$ after multiplying by the square root
of the comparable exponential weight. Further,
$\|C_*\|_\infty+{\rm Var}(C_*)\le C q |M_1-M_2|\le C\|F\|$.
Mollification at width $\delta$ in the factor gives an error bounded
by $C\sqrt\delta\|F\|$ in $\mathcal H$ by the BV translation bound in
Lebesgue $L^1$, boundedness of the weight and the sup norm estimate.
The mollified derivative has norm at most $C_\delta\|F\|$.
The term $c_1 f$ also has derivative bounded by $C_P\|F\|$.
Thus modulo a constant $C=c_1 h+C_{\rm reg}+C_{\rm err}$ where
the regular part has weighted first-order norm at most $C_\xi\|F\|$
and the error has norm at most $\xi\|F\|$. The constant drops out
of the equation before testing.

Use space-time weighted norms up to any terminal time, and put
$X=\|\sqrt{A_1}h\|$, $Y=\|\sqrt d\,U_y\|$.
The price derivative term paired with $BU$ gives the negative price
pairing above and a remainder bounded by $C_\lambda\|U\|\|F\|$.
The factor diffusion supplies $-Y^2$ since $(BU)_y=U_y$.
The commutator with $d_x$ costs $C Y^2/\lambda$ plus lower-order
terms, by the price convolution norm. Weight derivatives and drift
cost at most $C_\lambda\|U\|(\|U\|+\|F\|+Y)$.
The regular mixed part can be differentiated in the factor before
pairing with $BU$, costing $C_\xi\|U\|\|F\|$. The small error costs
$C\xi Y\|F\|$ plus lower-order terms.

For the remaining mixed term $D_x$ contracts in $L^2(w/d)$ for
$\lambda$ sufficiently large. Indeed for $g=Rk$, expand
$\int(w/d)|g_x+\lambda g|^2$ and integrate the cross term in price.
Its possible loss is bounded by $C\lambda\int(w/d)|g|^2$,
absorbed by the $\lambda^2$ term since $|d_x|/d$ is bounded.
Consequently the principal cross term costs at most $2\kappa XY$.
The reserve is at least
$$
 c_0\|f\|^2+(1-\kappa)(X^2+Y^2).
$$
Take $\xi$ small and $\lambda$ large, then absorb the lower-order
products by Young. We obtain
$$
 \|B^{1/2}U(t)\|^2+c_2\int_0^t(\|F\|^2+\|U_y\|^2)\,ds
 \le C\int_0^t\|U\|^2\,ds
$$
where the norms inside integrals are spatial. Gronwall gives equality
of the joint laws almost everywhere in time, hence at all dates by
weak continuity.

## Path laws

The denominators now agree almost everywhere for $q\,dt\,dx$.
Use this common measurable version and restart after any date with
laws weighted by the same bounded nonnegative function of finitely
many past observations. The new one-time measures are dominated by
the original ones up to a constant. Thus the same marginal square
bounds apply. If the weighted starting laws agree, the difference
equation above holds with fixed denominator, even though its price
mass difference need not vanish.

In this linear step $C_*=0$ and $J=A_1 F-(a\beta/M_1)\int_1^v F$.
Use instead $B=I$ and weight $w(y)e^{-k(W(y)-1)}$. It is comparable
to $w$ with bounded logarithmic derivative. In the new norm the
Volterra operator has norm at most $2\sqrt D/k$ by conjugation with
$e^{-k(v-1)/2}$ and Young's inequality in $dv$. Take $k$ large
so the price loss is below half the ellipticity reserve after
correlation. Use $h=F,f=0$ in the mixed argument. This proves equality
of the weighted laws at later dates. Induction over observation dates
gives equality on cylinders, hence equality of continuous path laws.

## A nonmonotone alternative

[The logarithmic slope test](LOG_SLOPE.md) gives another sufficient condition for this case.

Keep the same target, factor and correlation hypotheses. Instead of the
affine profile let the normalized multiplier be $v(t,x,s)$ with
$s=\psi(y)\in(0,1)$, where $\psi$ is a fixed increasing smooth
bijection with derivative satisfying the same conditions as $w$.
Assume $0<m\le v\le M$, uniform boundedness of its first two derivatives
in $s$, and $\sup_{t,x}\|v_s(t,x,\cdot)\|_{L^2(0,1)}<m$.
Time and price dependence can be merely Borel. For example
$v=1+\theta(t,x)\sin(2\pi s)$ works for $|\theta|\le 1/10$.
This alternative does not require the separate affine profile or a
fixed direction of monotonicity.

Use $w=\psi'$ and $B=I$. Integration of the factor derivative gives
$
 J(s)=\frac a{M_1}\left(v(s)F(s)+
 \int_0^1 [G_2(s)-1_{r\le s}]v_s(r)F(r)\,dr\right).
$
Here $G_2$ is the CDF in the coordinate $s$ under the full second
tilt. The kernel in brackets has absolute value at most one, so the
integral operator inside parentheses has norm at most $\|v_s\|_2$.
This gives a strict uniform reserve. The operators form a precompact
family in Hilbert-Schmidt norm by uniform Lipschitz continuity of
$v_s$ in $s$ and compactness of the CDFs in $L^2$. Multiplication
by $A_1$ has uniformly small mesh oscillation. The same projection
argument applies, and $q|M_1-M_2|\le\|v_s\|_2\|F\|$ handles the
mixed correction. In the linear step drop the CDF term and use the
same norm bound for the Volterra term. Use the smooth projection
split there too, so no smallness relative to the correlation gap
is needed. This proves path-law uniqueness also in this alternative.

The Lean module PointCumulative contains algebraic steps of the
comparison. The direct PDE, compactness and trajectory arguments here
are analytical and have not been formalized in full.
