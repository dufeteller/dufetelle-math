# A fixed rank-one correction for log-variance profiles

Under the real-line, drift, factor variance, price marginal and initial
conditions of [weighted tails](WEIGHTED_TAILS.md), consider

$$
V(s,x,y)=c(s,x)\exp(T(s,x)F(y)),\qquad
F(y)=\int_{-\infty}^y w(v)\,dv,\qquad 0\le T(s,x)\le 2Z.
$$

Here $s$ is calendar time, $c>0$ cancels in calibration, and $w$ is the
fixed probability density of that note. Take measurable section parameters
and first take zero correlation. The following comparison gives uniqueness
in law within the calibrated class for $0<Z<z_*$, where

$$
\sin z_*+\sinh z_*\cos z_*=0,\qquad \pi/2<z_*<\pi.
$$

Indeed $\cos z+\sin z/\sinh z$ is strictly decreasing on that latter
interval and changes sign. Numerically $z_*\approx1.875104069$ and the
limiting variance ratio is $\exp(2z_*)\approx42.52993$. The upper bound
must be strictly below the limit. No optimality claim is made.

[RankOne.lean](../LSV/Calibration/Comparison/RankOne.lean) checks the mean
reserve, determinant, elimination and uniform exclusion of nonzero modes
given the four scalar identities below. The abstract coercivity argument is formalized separately below.
The reduction to these operators and the stochastic application are analytical arguments outside Lean.

## Section form

Drop the common scale. Fix a time and price and write $U$ for the
difference of the two upper joint tails per unit price. Work in
$L^2(w\,dy)$ with $Q=I-p\Pi$, where $\Pi$ averages against $w$ and
$p=Z/(Z+\sinh Z)$. Thus $(1-p)I\le Q\le I$. This operator is the same at
every time and price. If $T=0$ the normalized price flux is simply $U$.

For $T>0$ set $t=TF(y)$ and $f(t)=e^t U(y)$. By integration of the
multiplier against the signed section, the price tail flux after removing
$a/M_1$ is

$$
A_H f(t)= f(t)+\int_t^T f(r)\,dr-H(t)\int_0^T f(r)\,dr.
$$

Here $H$ is the second section's upper tail after weighting by $V$ and
normalizing to mass one. Indeed the last integral is the difference of
the two unnormalized first moments of $V$ since the section masses agree.
The tail $H$ is a mixture of steps $1_{t<z}$, $0\le z\le T$.
For a step write $A_z$ and set $D=\int_0^T e^{-t} f$, $J=\int_0^T A_z f$.
Then $T\langle U,Q A_z f\rangle$ equals

$$
B_z(f)=\int_0^T e^{-t} f A_z f\,dt-\frac pT D J .
$$

## Excluding a kernel

Put $g=e^{-t/2}\int_0^t f$ on the left of $z$ and
$g=-e^{-t/2}\int_t^T f$ on the right. This parametrizes the direct sum of
the two $H^1$ spaces with zero outer traces and independent free traces
at $z$. In fact $f=e^{t/2}(g'+g/2)$ and $A_z f=e^{t/2}(g'-g/2)$.
Hence $B_z=\int(g'^2-g^2/4)-\lambda DJ$, with $\lambda=p/T$.

A vector in the kernel of the polarized form satisfies for all tests $k$

$$
\int(g'k'-gk/4)=\tfrac\lambda2(JD(k)+DJ(k)),
$$

where the two functionals on $k$ integrate $e^{-t/2}(k'+k/2)$ and
$e^{t/2}(k'-k/2)$ respectively. Interior testing gives
$-g''-g/4=\lambda(J e^{-t/2}-D e^{t/2})/2$, hence piecewise $H^2$.
The free boundary conditions are
$g'(z\pm)=\lambda(J e^{-z/2}+D e^{z/2})/2$.
Consequently $g+\lambda(J e^{-t/2}-D e^{t/2})$ solves the homogeneous
oscillator equation with derivative zero at the split. It equals
$x\cos((z-t)/2)$ on the left and $y\cos((z-t)/2)$ on the right,
using $x,y$ here for amplitudes only.

Set $A=z/2$, $B=(T-z)/2$, $X=A+B$. Outer traces and the means give

$$
\begin{aligned}
x\cos A&=\lambda(J-D), &y\cos B&=\lambda(e^{-X}J-e^X D),\\
(1-p)D&=x\sin A+e^{-X}y\sin B,&
(1-p)J&=-x\sin A-e^X y\sin B.
\end{aligned}
$$

For the cosine mode the two integrands have primitives
$-e^{-t/2}\sin((z-t)/2)$ and $e^{t/2}\sin((z-t)/2)$.
The particular terms contribute $pD,pJ$. For an empty half use its
outer equation to define the unused amplitude, whose sine coefficient
vanishes. Eliminating the means gives the matrix

$$
\begin{pmatrix}
\cos A+2u\sin A & 2u\cosh X\sin B\\
2u\cosh X\sin A & \cos B+2u\sin B
\end{pmatrix},\qquad u=\lambda/(1-p).
$$

Its determinant is
$\cos X+2u\sin X+(1-(2u\sinh X)^2)\sin A\sin B$.
Since $2u=Z/(X\sinh Z)$, convexity of $\sinh$ and concavity of $\sin$
on $[0,Z]$ give $2u\sinh X\le1$ and $2u\sin X\ge\sin Z/\sinh Z$.
Thus the determinant is at least $\cos Z+\sin Z/\sinh Z>0$.
Both amplitudes and means vanish, so the kernel is trivial.

## From injectivity to a common lower bound

Use $v(r)=e^{-Tr/2}f(Tr)$ on $(0,1)$ and parameter $\alpha=z/T$.
The polarized form $B_z/T$ is represented by the identity plus a compact
self-adjoint perturbation. Indeed the integral term before symmetrization
has kernel $T e^{T(s-r)/2}(1_{r<s}-1_{r<\alpha})$ and the mean product
is finite rank. These kernels vary continuously in Hilbert-Schmidt norm
by dominated convergence, including the endpoints. At $T=0$ the limiting
operator is $I-p\Pi$ on the unit interval. The infimum of the spectrum
is norm-continuous and could only reach zero through a zero eigenvalue
by compactness of the perturbation. The kernel calculation rules this out.
Compactness of $[0,2Z]\times[0,1]$ therefore gives a common $\delta>0$.
Averaging over the steps yields
$\langle U,Q A_H f\rangle\ge\delta\int w V U^2$.

## Applying the corrected test

Use the notation and weak equation of [weighted tails](WEIGHTED_TAILS.md).
After conjugation by $e^{x/2}h$, $h=\sqrt w$, the correction becomes
$\mathcal Q=I-p|h\rangle\langle h|$ in the factor variable.
Keep the preliminary uncorrected projection estimate there, which uses
only square integrability of the sources. Then test the projected equation
with $P^{-1}\mathcal Q u_n$, projecting the test back as needed.
The correction commutes with price operators. Its factor derivative is
$\partial_y(\mathcal Q u_n)=\partial_y u_n-p h'\langle h,u_n\rangle_y$.
Since $h'\in L^2$, the extra term converges strongly in the price
negative norm, bounded there by $p\|h'\|_2 A_0$ in the limit.
The outer projections converge strongly too. Thus the original limiting
argument applies without commutation of the factor projection and the correction.

The time energy lies between $(1-p)A_0^2$ and $A_0^2$.
The price pairing supplies $\delta E_0$ and factor diffusion supplies
$d A_1^2$ up to an error bounded by $C A_0 A_1$. The drift and lower terms
cost at most $C A_0(A_0+A_1+\|u\|_2)$. Young's inequality and Gronwall
give equality of all one-time laws. The same proof allows the correlation
bounds in that note with $K^2<\delta$, using $L=2Z e^{2Z}$, $I=v_-=1$.
Indeed the added mixed term costs at most $C A_0\|z\|_2$ and the leading
mixed term is unchanged. This is an implicit smallness condition.

For the cylinder induction the denominator is already common, so the
step at zero gives exactly the needed flux even for unequal masses.
This yields path-law equality. The profile and factor restrictions remain
additional to the general existence hypotheses.

## Mixtures, reflection and perturbations

The same comparison applies to a larger class, including nonmonotone
profiles. Keep the assumptions above on the price, drift, initial law and
factor diffusion and take zero correlation. After removing a common
positive section scale, use the probability coordinate $r=F(y)$ and allow

$$
V(s,x,y)=W_{s,x}(r)+R_{s,x}(r),\qquad
W_{s,x}(r)=\int e^{T r_\sigma}\,\nu_{s,x}(dT,d\sigma),
\quad r_+=r,\quad r_-=1-r.
$$

Here $\nu$ is any measurable probability kernel on
$[0,2Z]\times\{+,-\}$. Assume measurable Lipschitz remainders with
$\|R\|_\infty+\|R'\|_\infty\le\epsilon<\min(1,\delta)$ uniformly,
where the derivative is in the probability coordinate and the derivative
norm is essential. The constant $\delta$ is the **unweighted** lower bound
from the preceding argument, since each component is at least one.
It need not be computed to take $R=0$.

To check the assertion, fix the actual tilted tail $H$ built with the
full multiplier of the second law, and define on $L^2(0,1)$

$$
L_H(V)U(r)=V(r)U(r)+
\int_0^1(1_{r<v}-H(r))V'(v)U(v)\,dv.
$$

The normalized difference flux equals this expression by integration by
parts, with $a/M_1$ outside. This formula uses equality of the price
marginals. For the later path comparison use $H=0$ and the already fixed
denominator. **Do not recompute the tilted tail for each component.**
For fixed $H$ the operator is linear in the profile. The previous
step estimate was uniform over all tilted tails, including steps at both
endpoints, irrespective of how those tails were produced.

Reflection $S U(r)=U(1-r)$ is unitary and commutes with $Q$. Direct
substitution gives $S L_H(V) S=L_{1-SH}(SV)$, ignoring the null diagonal.
The reflected tail remains decreasing in $[0,1]$ and is a mixture of
steps up to null sets. In particular $H=0$ reflects to the step at one.
Thus both orientations have the same lower bound $\delta$ for
$\langle U,Q L_H(V)U\rangle/\|U\|_2^2$. Bounded component derivatives
justify differentiation under the mixture and Fubini, so the bound
survives integration against $\nu$. For example equal weights on the two
orientations at one positive length give a profile with an interior minimum.

Finally $\|Q\|\le1$ and the integral part of $L_H(R)$ has
Hilbert-Schmidt norm at most $\|R'\|_\infty$ since the square has area
one and $|1_{r<v}-H(r)|\le1$. Hence the remaining lower bound is
$\delta-\epsilon$. The multiplier lies between $1-\epsilon$ and
$e^{2Z}+\epsilon$, with $|V_y|\le(2Z e^{2Z}+\epsilon)w$.
In the energy proof use $(\delta-\epsilon)/(e^{2Z}+\epsilon)$ as the
coefficient of $E_0$. All estimates are uniform in the section parameters,
so the same zero-trace and cylinder arguments apply.

[Fredholm.lean](../LSV/Calibration/Comparison/Fredholm.lean) proves
the abstract uniform coercivity step for a continuous symmetric family
of compact perturbations of the identity on a compact connected parameter
space. It also proves the averaging and operator perturbation estimate
given the component bounds and scalar integral identities. Instantiating
these lemmas with the specific integral operators, deriving the kernel
equations and the stochastic argument remain outside Lean.
