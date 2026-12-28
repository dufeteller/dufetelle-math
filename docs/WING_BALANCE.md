# Conditional variance from the first moment equation

[Price blocks](PRICE_BLOCKS.md) replace the pointwise lower slope for separable and some nonseparable targets.

## Statement

Take [the finite price moment theorem](WING_MOMENTS.md) without
its annular moment test. Keep its bounded, uniformly elliptic
real-factor model, matching initial levels, solution regularity
and logarithmic reference score hypotheses. In this note suppose
$V$ has bounded continuous first time and first and second spatial
derivatives (in particular bounded smooth autonomous multipliers
are allowed). Put
$$
 n=E_r[V\mid X=x],\qquad w=E_r[V^2\mid X=x]/n,\qquad
 \ell=(\log q)_x,\quad \xi=x-x_0 .
$$
For each fixed $a_*>0$ assume on $|\xi|\ge a_*$ at small times
$$
 |\ell|\ge c_{a_*}|\xi|/t,\qquad
 |n_x|+|w_x|\le C_{a_*}t^{-\gamma},\qquad 0\le\gamma<1/2.
$$
Bounds on the moment gradients are needed only up to the moving
cutoff enlarged by a fixed factor. Then the original path laws
coincide. In particular there is **no time derivative bound on the
conditional moments at zero**, and no separate conditional variance
assumption. The extra hypotheses are not proved under (H), (L), (C).

The price slope condition holds for every spatially constant
$a(t,x)=a(t)$ under (H), even measurable in time: with
$A=\int_0^t a(s)ds$ the score is $-\xi/A-1/2$. For general
space dependence the lower slope condition is an additional
assumption here. We derive the needed integrated upper bound.

## Balance law

Use the reference generator $\mathcal L$ with drift $(-A_r/2,b)$,
variance entries $A_r=aV/n,d$ and covariance $c_r=\rho\sqrt{A_r d}$.
Let $G=E_r[A_r V_x+c_r V_y\mid X=x]$ and
$f=2E_r[(\partial_t+\mathcal L)V\mid X=x]$. Both are bounded.
Testing the joint equation by $V$ times a price test function gives
$$
 2(qn)_t=(aqw)_{xx}+(aqw)_x-2(qG)_x+qf,\qquad
 2q_t=(q\beta)_x,\quad\beta=a\ell+a_x+a .
$$
The mixed term is included in $G$ and $f$. Write
$D=w-n=\operatorname{Var}_r(V\mid X=x)/n\ge0$ and
$B=\beta D+a w_x-2G$. Subtracting $n$ times the second equation
and dividing by $q$ yields
$$
 2 n_t=B_x+\ell B+\beta n_x+f.
$$
These are distributional identities on positive strips. Product
rules can also be implemented by testing against a compact price
cutoff divided by $q$ after one spatial integration by parts.
The strip assumptions justify the time product and spatial first
derivatives locally. No second derivative of $a$ is needed.

In particular $\ell\beta D\ge c\ell^2 D-CD$ by uniform ellipticity,
bounded $a_x$ and Young. This sign is the reason to use the first
moment equation rather than estimate both equations in absolute value.

## Integrated price score

On $s<t<2s$ let $R\ge a_*/2$ and use a price annulus
$R/2\le|\xi|\le 4R$. Jensen for the conditional reference score
gives $\int q\exp(\lambda t\ell^2)dx\le e^{h(t)}$ because
$\ell=E_r[(\log r)_x\mid X=x]$. The [spatial lower estimate](SCORE_LOWER.md)
gives $q\ge c t^{-1/2}\exp(-C(1+h+R^2/t))$ there by factor integration.
Jensen now with normalized Lebesgue measure on the annulus gives
$$
 \fint_{\rm annulus} \ell^2 dx\le C t^{-1}(1+h+R^2/t)
$$
for $s$ sufficiently small relative to $a_*^2$. The dyadic bound
on $h$ and Cauchy-Schwarz imply
$\int_s^{2s}\int_{\rm annulus}|\ell|dxdt\le C R^2$.
All constants below can depend on $a_*$.

## Annular estimate and spatial interpolation

Use a nonnegative cutoff equal to one for $R\le|\xi|\le2R$,
supported on the preceding annulus with derivative at most $C/R$.
Integrate the balance law in space and over the time slab.
The endpoint contribution of $n$ is at most $CR$ by boundedness.
The flux against the cutoff derivative costs at most
$C(R^2+sR(1+s^{-\gamma}))/R$. The remaining lower-order terms
cost at most $C(1+s^{-\gamma})(R^2+sR)$ by the integrated score.
The good sign and the assumed lower slope thus give
$$
 \frac{R^2}{s^2}\int_s^{2s}\int_{R\le|\xi|\le2R}D\,dxdt
 \le C_{a_*}s^{-\gamma}R^2 .
$$
In particular on each such annulus the time average of the
**unweighted spatial integral** of $D$ is $O(s^{1-\gamma})$,
uniformly even as the radius grows.

For one connected half-annulus write $I(t)=\int D(t,x)dx$ there.
By integrating $(D^2)_x$ from a point where $D\le I/R$,
$$
 \sup D^2\le (I/R)^2+ C s^{-\gamma} I
 \le C_{a_*}s^{-\gamma} I ,
$$
using $I/R\le\sup V$. Thus the time average of the spatial
supremum is $O(s^{1/2-\gamma})$. Cover
$a_*\le|\xi|\le s^{-m}$ by $O_{a_*,m}(1+|\log s|)$ dyadic
annuli, for any fixed $m$ allowed by the gradient assumption.
For $m$ as in the finite price moment theorem the required enlarged
range may be taken as $|\xi|\le 8\cdot 2^m t^{-m}$.
Since the variance is $nD$, its time-averaged supremum in this
moving region tends to zero at least as fast as
$C(1+|\log s|)s^{1/2-\gamma}$. This implies the required lower
logarithmic average by summing slabs with measure $dt/t$,
and hence the finite price moment criterion, because $q$ has unit
mass. Its conclusion identifies the one-time and then the path laws.

The argument leaves open the gradient estimates, the reference
score condition, the general price slope, and extensions beyond
bounded nondegenerate coefficients. The Lean additions isolate
algebraic steps only.
