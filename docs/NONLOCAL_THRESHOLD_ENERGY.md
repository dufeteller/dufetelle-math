# A sharp diagonal threshold and a nonlocal improvement for the cumulative energy

In [cumulative multiplier uniqueness](CUMULATIVE_MULTIPLIER_ENERGY.md)
replace the contrast restriction $\log(M/m)<2$ by
$$
 \log(M/m)<\pi+\delta_*
$$
for a universal $\delta_*>0$ (not quantified here). All other
assumptions of that theorem remain. In particular there is no
conditional-law regularity test. We prove the claim for one
common quadratic form for all probability distributions in the
threshold equation. We also identify the exact obstruction for
positive diagonal weights in that equation.

## 1. A logarithmic coordinate

Let $0<A<B$, $L=\log(B/A)$. For a point mass at $p$ write
$T_p G=zG-\int_A^z G+1_{z\ge p}\int_A^B G$.
The general operator is its probability average. Use
$x=\log(z/A)$, $s=\log(p/A)$, $u(x)=\sqrt z G(z)$ so
$\|u\|_{L^2(dx)}=\|G\|_{L^2(dz)}$. The image
$h_s(x)=(T_pG)(z)/\sqrt z$ is
$$
 h_s(x)=
 \begin{cases}
 u(x)-\int_0^x e^{(y-x)/2}u(y)dy,&x<s,\\
 u(x)+\int_x^L e^{(y-x)/2}u(y)dy,&x>s .
 \end{cases}
$$
For the diagonal metric with weight $1/z$ the dissipation is
$\int_0^L u h_s\,dx$. On the left interval take
$v=e^{-x/2}\int_0^x e^{y/2}u(y)dy$, on the right take
$v=-e^{-x/2}\int_x^L e^{y/2}u(y)dy$. These are separate functions
with no matching condition at $s$. On each interval
$$
 u=v'+v/2,\quad h_s=v'-v/2,\quad uh_s=|v'|^2-|v|^2/4.
$$
The functions vanish at the respective outer endpoints. On an
interval of length $d$ with one endpoint zero,
$\int v^2\le4d^2\int|v'|^2/\pi^2$ by reflection and Dirichlet
Poincare. Also $\|u\|\le(1+d/\pi)\|v'\|$. Consequently for $L<\pi$
$$
 \int_A^B G T_pG\,dz/z\ge
 \frac{\pi-L}{\pi+L}\int_A^B G^2 dz. \tag{1}
$$

## 2. Why changing the diagonal weight cannot go farther

For a general bounded positive diagonal weight $w(z)$ the same
integrand is multiplied by $z w(z)$. At $s=L$ choose
$v=\sin(\pi x/(2L))$ and at $s=0$ choose
$v=\cos(\pi x/(2L))$. Both give valid inputs $u=v'+v/2$.
The sum of the two weighted integrands is exactly
$$
 z w(z)\left(\frac{\pi^2}{4L^2}-\frac14\right).
$$
For $L\ge\pi$ at least one form is nonpositive. Thus no common
positive diagonal weight on this whole interval gives strict
coercivity for every point mass and every input. This is a
statement about this operator test, not a nonuniqueness result.

## 3. Subtract one common mode

For $\alpha>0$ consider instead the bilinear form
$$
 \mathcal Q(G,H)=\int_A^B GH\,dz/z
 -\alpha\left(\int_A^B G\,dz/z\right)
         \left(\int_A^B H\,dz/z\right).
$$
It is equivalent to the diagonal metric when $\alpha L<1$
by Cauchy–Schwarz. The dissipation becomes
$$
 \mathcal Q(G,T_pG)=\int u h_s\,dx-\alpha M(u)N_s(u),\quad
 M=\int_0^L e^{-x/2}u\,dx,\quad
 N_s=\int_0^L e^{x/2}h_s\,dx.
$$
The two factors of $\sqrt A$ cancel.

At $L=\pi$ the diagonal form is nonnegative for every $s$.
For $0<s<L$ it is strictly coercive by the two interval estimates.
At the endpoints its only nonzero null directions, up to scaling,
are the following, with $c=\cos(x/2)$ and $b=\sin(x/2)$:
$$
\begin{array}{c|c|c|c|c}
 s&u&h_s&M&N_s\\ \hline
 \pi&c+b&c-b&2&-2\\
 0&c-b&-c-b&2e^{-\pi/2}&-2e^{\pi/2}
\end{array}
$$
These follow from the equality cases of the reflected inequality
and direct integration. In particular $M N_s=-4$ for both
representatives. Subtraction strictly improves both null directions.

Here is the uniformity argument. Write $h_s=(I+K_s)u$.
The triangular kernels above are Hilbert–Schmidt and depend
continuously on $s$ in that norm, including at the endpoints.
If unit vectors $u_j$ have diagonal dissipation tending to zero,
pass to $s_j\to s$ and $u_j\rightharpoonup u$. Compactness gives
$\langle u,K_su\rangle=-1$. Nonnegativity forces $\|u\|\ge1$,
so convergence is strong and $u$ is a unit null vector.
Both tabulated representatives have squared norm $\pi+2$ or
$\pi-2$ respectively. Thus there exists $a_0>0$ such that
diagonal dissipation below $a_0$ on the unit sphere implies
$M N_s\le-2/(\pi+2)$ uniformly. Otherwise the preceding sequence
would contradict the table. On the rest of the sphere the product
is uniformly bounded in absolute value by some finite $K$.
Take $0<\alpha<\min(1/(2\pi),a_0/(2(1+K)))$. The corrected
dissipation on the unit sphere is bounded below by
$\min(2\alpha/(\pi+2),a_0/2)>0$.

Finally rescale $x=Lr$, $s=L\sigma$ unitarily onto $[0,1]$.
The transformed triangular kernels have the fixed triangle
indicators cut at $\sigma$ and factors $L e^{L(r'-r)/2}$.
They depend continuously on $L$ in Hilbert–Schmidt norm uniformly
in $\sigma$ near $\pi$. The two moment functionals have the same
uniform norm continuity by their explicit formulas. Thus the
strict lower bound persists up to $\pi+\delta_*$ for some
$\delta_*>0$, shrinking it also to keep $\alpha L<1$.
Averaging over $p$ proves the bound for every probability law.
For shorter intervals use (1) or the corrected form near $\pi$.

## 4. Insertion into the path argument

Enlarge the actual multiplier interval slightly inside the proven
range as in the parent theorem. In its Section 5 replace the
squared threshold norm of $H$ by $\int\mathcal Q(H,H)dx$ in
physical price coordinates. The bilinear form is fixed, bounded
and symmetric, hence commutes with price and time differentiation.
The principal contribution is now
$-\int k\mathcal Q(G,\mathcal L_F G)dx$, bounded above by a
strict negative multiple of $\|G\|^2$. The replacement error
is at most $o(\sqrt e)\|G\|\|D\|$ times the fixed operator norm,
and the other test derivatives still cost the former lower-order
bounds times that norm. Norm equivalence preserves the initial
trace. The same energy combination, resolvent inversion and
separate cylinder restart give equality of continuous path laws.

This is an analytical proof, not a Lean certificate. It provides
an explicit usable range $M/m\le e^\pi$ and an existential open
extension. Arbitrary contrast, removal of the multiplier tail and
smoothness hypotheses, and degeneracies are not resolved.
