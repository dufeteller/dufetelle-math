# Negative Sobolev comparison from a point without competitor regularity

## Result

Consider the calibrated log price and real factor
$$
 dX=-A_p\,dt/2+\sqrt{A_p}\,dW,\qquad
 dY=b(t,X,Y)\,dt+dB,\qquad
 A_p=a(t,x)V(t,x,y)/m,\quad m=P(V),
$$
with independent Brownian drivers, common deterministic start and
conditional section $P$ of the competing law $p$. Take (H), bounded
Borel $b$ and $0<v_-\le V\le v_+<\infty$. Use the common calibrated
price marginal $q$, with $\|q_t\|_2\le C t^{-1/4}$, as follows
from the scalar Gaussian upper bound. Let a reference solution have
density $r=qR$, $n=R(V)$. Put $h(y)=(1+y^2)^{-1}$.
Assume the following on the data and reference alone.

* Near zero $\operatorname{osc}_y V(t,x,\cdot)\le C t^\gamma$
  uniformly in $x$, and
  $\sup_x\|R(t,x,\cdot)/\sqrt h\|_2\le C t^{-\beta}$
  with $0\le\beta<\min(\gamma,3/4)$.
* On every closed positive strip $R/h$ and its first time and
  first and second spatial derivatives are bounded and continuous.
  The bounds may depend on the strip.

Then all calibrated weak solutions have the same joint law at each
date. If the fixed reference dynamics are unique in law from the
given start, their trajectory laws agree as well. **No density,
score, trace rate or smoothness is prescribed for the competitor.**

This covers the entire horizon of the
[nonconstant Gaussian example](MIXED_RESIDUAL_MOMENTS.md).
There $\gamma=2$, $\beta=1/4$, $R=g_t$ and the fixed mean is
one. The fixed coefficients are spatially Lipschitz, so this gives
unconditional uniqueness in law among calibrated weak solutions
of that example, for the full stated amplitude range.

## 1. Energy for a price flux with a numerical range bound

Write $d=p-r$ for the signed measure difference and $L=A_p p-A_r r$
for the price flux difference, where $A_r=aV/n$. Distributionally,
$$
 2d_t=\partial_{xx}L+\partial_{yy}d+
                   \partial_x L-2\partial_y(bd).
 \tag{1}
$$
In this equation the subscript $t$ denotes differentiation.
For a positive weight multiplier $w$ set $v=wd$, $U=wL$.
If $w_t/w,w_i/w,w_{ij}/w$ are bounded, the product rule gives
$$
 2v_t=\partial_{xx}U+\partial_{yy}v+
             \partial_x F_1+\partial_y F_2+F_0 ,
 \tag{2}
$$
where the $F_i$ are bounded linear combinations of $U,v$
with measurable coefficients. For instance
$w\partial_{xx}L=\partial_{xx}U-2\partial_x(w_x L)+w_{xx}L$.
This uses no derivative of $m$ or $b$.

For $K>0$ put $G=(1-K\partial_{xx}-\partial_{yy})^{-1}$
on the whole plane, $E=\langle v,Gv\rangle$. Suppose $v,U$
are space-time $L^2$ and at a.e. time
$$
 \|U\|_2\le M\|v\|_2,\qquad
 \langle U,v\rangle\ge c\|v\|_2^2,\quad c>0 .
$$
Choose $K$ so large that $\theta^2=1-2c/K+M^2/K^2<1$.
Then $\|U-Kv\|_2\le K\theta\|v\|_2$. Testing (2) against $Gv$
gives
$$
 E'=E-\|v\|_2^2+\langle U-Kv,\partial_{xx}Gv\rangle+
      \langle F_0,Gv\rangle-\sum_i\langle F_i,\partial_iGv\rangle .
$$
The Fourier multiplier bounds are
$\|\partial_{xx}Gv\|_2\le\|v\|_2/K$ and
$\|Gv\|_2+\|\nabla Gv\|_2\le C_K\sqrt E$.
Young's inequality yields $E'+(1-\theta)\|v\|_2^2/2\le C E$.
For the energy identity, (2) puts $v_t$ in $L^2_t H^{-2}$.
Equivalently $G^{1/2}v$ lies in $L^2_t H^1$ with derivative
in $L^2_t H^{-1}$, so it has a continuous $L^2$ representative
and the usual energy chain rule follows by time smoothing.
Distributional continuity at a zero initial difference identifies
its initial trace as zero.

## 2. Obtaining the needed integrability from measures

Start with $w=h^{-1/2}$ and a nonnegative spatial mollifier of mass
one, writing a superscript $\epsilon$ for convolution. All weighted
measures have uniformly bounded total variation by bounded factor
drift and Brownian moments. Thus the convolved equation has the
energy identity directly for each fixed mollifier, starting with
$v^\epsilon=0$ at the left endpoint whenever the laws agree there.

Near zero $|A_p-a|+|A_r-a|\le C t^\gamma$ regardless of the
conditional section. Set $K=(a_{\min}+a_{\max})/2$. For a mollifier supported in a ball of radius $\epsilon$,
$$
 |U^\epsilon-Kv^\epsilon|
 \le (K-a_{\min})|v^\epsilon|
       +C(t^\gamma+\epsilon)(|v^\epsilon|+2(wr)^\epsilon).
$$
Instead of paying the $\epsilon$ term against $r$ near zero,
use $\|(wr)^\epsilon\|_2\le C/\epsilon$ by the measure bound
in dimension two. The time integral of its squared product with
$\epsilon$ is uniformly bounded. The $t^\gamma$ term is bounded
in $L^2$ since $\|wr\|_2\le C t^{-\beta-1/4}$.
These estimates follow by freezing $a(t,x)$ at the convolution
center and using $(wp)^\epsilon=v^\epsilon+(wr)^\epsilon$.

For the lower order terms one must also avoid an unweighted
$wr$ cost. Here $w$ depends only on the factor, so $F_1=U$,
$F_2,F_0$ are bounded coefficients times $v$. Spatial convolution
of a measurable coefficient times $v$ need not be controlled by
$|v^\epsilon|$. Nevertheless each such term has $L^2$ norm at
most $C(\|v^\epsilon\|_2+2\|(wr)^\epsilon\|_2)$.
To justify a uniform energy bound even if $\|wr\|_2$ is not
square integrable in time, use the following refinement for these
first and zeroth order terms. For $f=(cv)^\epsilon$ with $c$
bounded, $\|f\|_1\le C$, hence
$$
 \|f\|_{4/3}\le C\|f\|_2^{1/2}.
$$
In dimension two the Sobolev interpolation estimate gives
$\|\nabla Gv^\epsilon\|_4+\|Gv^\epsilon\|_4
 \le C_K (E^\epsilon)^{1/4}\|v^\epsilon\|_2^{1/2}$.
The product is bounded by
$\delta\|v^\epsilon\|_2^2+C_\delta(1+E^\epsilon+
\|wr\|_2)$ by Young's inequality. This last cost is integrable
provided $\beta<3/4$.

Take a short fixed interval and small mollifier radii so that
the coefficient on $\|v^\epsilon\|_2$ in the second order estimate
is at most $K-\delta_0$ for some $\delta_0>0$. The $F_1$ term
uses the same estimate for $U^\epsilon$ and the $L^2$ gradient
bound. Absorb the small Young terms. Grönwall now bounds
$\int\|v^\epsilon\|_2^2$ uniformly, giving $wd\in L^2$ by weak
compactness and distributional convergence.

On a remaining positive strip starting at a date of equality
repeat the argument with $K$ the midpoint of the uniform positive
bounds on $A_p,A_r$. Now
$|U^\epsilon-Kv^\epsilon|\le (K-\underline A)
(|v^\epsilon|+2(wr)^\epsilon)$, where $\underline A$ is their
common lower bound, and $wr$ is square integrable there.
This proves the same integrability without small contrast.

## 3. Initial comparison

For almost every positive time and price the difference now has a
density with zero factor integral. Since both price marginals equal
$q$, the exact flux formula is
$$
 L=\frac{aV}{m}\left[d-\frac Rn\int Vd\,dy\right].
 \tag{3}
$$
In the integral $V$ may be centered by any function of time and
price. Thus $|\int Vd\,dy|\le Ct^\gamma\|\sqrt h\|_2
\|wd\|_{L^2_y}$. The rank-one term after weighting has norm
at most $Ct^{\gamma-\beta}\|wd\|_{L^2_y}$. Shorten the initial
interval so that this is less than half the ellipticity lower
bound times the norm. This gives both numerical range estimates
of section 1 and $U\in L^2$. The zero trace in distributions
follows from the common start and path continuity. Section 1
gives equality on that interval.

## 4. Positive strips at arbitrary contrast

On the remaining strip, after section 2, change the multiplier to
$w=(R+\delta h)^{-1/2}$ for a fixed sufficiently small $\delta>0$.
This is comparable to $h^{-1/2}$ and has the relative derivative
bounds required in section 1. Put $s=R+\delta h$,
$z=d/s$ and $l=\int Vd\,dy$. In each section
$\int sz=0$ and $\|wd\|_2^2=\int sz^2$. By (3),
$$
 (m/a)\langle U,v\rangle_y
 =\int Vs z^2-\frac{l^2}{n}
       +\frac{\delta l}{n}\int Vh z .
$$
Write $n_s=\int Vs=n+O(\delta)$. The expression with
$l^2/n_s$ subtracted from the first term is
$\min_c\int Vs(z-c)^2\ge v_-\int sz^2$, by the zero mean.
Changing $n_s$ to $n$ costs at most $C\delta\int sz^2$,
since $|l|\le C\|wd\|_2$. The last term costs at most
$C\sqrt\delta\int sz^2$, using $h^2/s\le h/\delta$.
This proves strict coercivity for fixed small $\delta$.
Boundedness follows from $R^2/s\le R$ and the same bound on $l$.
Integrate in price and apply section 1. Hence the laws coincide
almost everywhere in time, and at every time by weak continuity.

Common one-time laws give common conditional means almost everywhere
for $dt\,q_t(dx)$. By occupation and Itô isometry changing versions
on this null set does not affect the equations. Fixed-coefficient
uniqueness in law therefore gives the stated path conclusion.

The proof is analytical without Lean verification. The small-time
oscillation condition excludes a general autonomous nonconstant
multiplier. The positive-strip reference derivative bounds and
independent unit factor noise are additional restrictions. No claim
of uniqueness under the primitive assumptions alone is made.

[Two negative energies](TWO_NEGATIVE_ENERGIES.md) remove the small oscillation condition with a concentrated reference section.
