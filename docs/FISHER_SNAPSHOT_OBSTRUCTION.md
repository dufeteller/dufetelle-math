# Bounded Fisher information does not close the instantaneous KL estimate

This tests a proposed shortcut in [centered comparison](CENTERED_ENTROPY_CONTINUATION.md).
It is **not** a counterexample to LSV uniqueness. We test the forward
operator on smooth snapshots, without asserting reachability from
a common joint point.

Fix $a=s=1$, zero correlation and zero factor drift. Write $q$ for
the Gaussian price density of mean $-1/2$ and variance one and $\phi$
for the standard Gaussian factor density. There is a single smooth
bounded positive multiplier and a sequence of pairs with exactly
these marginals, uniformly comparable to $q\phi$, with both ordinary
Fisher informations bounded and relative entropy tending to zero,
yet strictly positive limiting lower bound on instantaneous KL
production. Thus even an arbitrary vanishing modulus of the entropy
cannot bound production uniformly on these static classes.

## 1. A direction of positive production

Set $h(y)=\tanh(ky)$ and $V=1+c h$, $c=9/10$.
For $|u|\le3/4$ write $\pi_u=\phi(1+u h)$ and
$T(u)=V\pi_u/(1+c u\int h^2\phi)$.
Take $p_i=q\pi_{u_i(x)}$. Let $z=\partial_x\log(p_1/p_2)$.
For the forward operators
$\mathcal L_i^*p_i=(\partial_{xx}+\partial_x)(qT(u_i))/2+
\partial_{yy}p_i/2$, define the instantaneous derivative by
testing with $1+\log(p_1/p_2)$ and $-p_1/p_2$, respectively.
Twice this derivative has price part
$$
 -\int z\left[(\partial_x+1)(qT(u_1))
 -\frac{\pi_{u_1}}{\pi_{u_2}}(\partial_x+1)(qT(u_2))\right]dxdy .
$$
The factor part is $-\int p_1|\partial_y\log(p_1/p_2)|^2$.
For slopes $(u_1',u_2')=(1/2,1)$ the quadratic price coefficient
after removing $q$ is
$$
 -\int \left(\frac{h/2}{1+u_1h}-\frac h{1+u_2h}\right)
 \left(\tfrac12 T'(u_1)-\frac{1+u_1h}{1+u_2h}T'(u_2)\right)dy.
$$
At $(u_1,u_2)=(-1/2,0)$ take $k\to\infty$. Dominated convergence
applies since all denominators are separated from zero and
$|T'|\le C\phi$. For limiting signs $\sigma=\pm1$ the derivative
of the corresponding flux mass is
$\sigma(1-c^2)/(2(1+cu)^2)$. The positive sign contributes zero.
The negative sign has log derivative $2/3$ and density ratio $3/2$.
The coefficient is therefore
$$
 \frac{1-c^2}{3}\left(\frac{1/2}{(1-c/2)^2}-\frac32\right)
 =\frac{19}{300}\frac{37}{242}>0.
$$
Fix a finite sufficiently large $k$ once and for all. By continuity
the coefficient is bounded below by a positive constant on a
neighborhood of this pair.

## 2. Concentrate the gradients while preserving both marginals

Let $R\to\infty$, $l=1/R$, $m=q(R)l$ and $N=m^{-1/2}$.
On $I=[R,R+l]$ use $\xi=(x-R)/l$. Choose smooth cutoffs
$0\le\chi,\psi\le1$ compactly supported in $(0,1)$, with $\psi$
nonzero and $\chi=1$ on a neighborhood of its support. Set
$$
 (u_1,u_2)=(-\chi/2,0)+
 \epsilon(1/2,1)\psi(\xi)\sin(N(x-R))
$$
extended by zero. Fix $\epsilon>0$ sufficiently small for the
oscillating pair to stay in the positive neighborhood.
Subtract from each component its $q$-mean times a fixed smooth
compact bump near zero of $q$-integral one. These corrections
are $O(m)$ in $C^1$, disjoint from $I$, and enforce the exact
factor marginal. The price marginal follows from oddness of $h$.

On $I$, $q/q(R)$ is uniformly bounded above and below. The leading
slope is $\epsilon N(1/2,1)\psi\cos(N(x-R))$, with remainder
of weighted squared norm $O(m R^2)=o(1)$. The leading scalar slope
has weighted squared norm bounded above and away from zero since
$mN^2=1$ and $Nl\to\infty$ (integrate $\psi^2\cos^2$ in $\xi$).
Hence the quadratic contribution has positive lower limit, using
bounded coefficients and Cauchy–Schwarz for all slope errors.
The terms containing $q'+q$ on $I$ cost $O((1+R)\sqrt m)$ by
Cauchy–Schwarz. The central corrections contribute $o(1)$.
The factor term costs $O_k(m+m^2)$ since $h'$ is fixed and bounded.

Finally the two Fisher informations are uniformly bounded by
the Gaussian contributions, bounded factor derivatives and the
bounded weighted squared slope norms. Relative entropy is $O(m)$
by uniform density ratios and the small central corrections.
This proves the claimed obstruction. Even integrable-in-time
Fisher bounds alone cannot justify a universal pointwise estimate
of this kind by static density inequalities. A dynamical argument
may still exploit the evolution, integrated cancellations, or
additional bounds on the conditional means.
