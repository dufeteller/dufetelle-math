# Exact contrast limit for the rank-one threshold correction

Use the [nonlocal threshold energy](NONLOCAL_THRESHOLD_ENERGY.md).
Let $z_*$ be the unique root of
$$
 \cos z\,\cosh z=-1,\qquad \pi/2<z<\pi .
$$
The common rank-one metric there works for every
$$
 L=\log(B/A)<2z_*,\qquad
 \alpha=\frac1{L+2\sinh(L/2)}. \tag{1}
$$
No member of this particular one-parameter family works on the
whole operator test when $L\ge2z_*$. Numerically $2z_*\simeq
3.75020814$ and $\exp(2z_*)\simeq42.52993$.
Thus [cumulative multiplier uniqueness](CUMULATIVE_MULTIPLIER_ENERGY.md)
holds with the strict condition $M/m<\exp(2z_*)$ in place of
$M/m<e^2$, retaining its other assumptions.

## 1. Splitting at the threshold

Use the preceding note's log variables $x,s,u,h_s$ and its
piecewise primitive $v$. Put $l=s$, $r=L-s$. On the left keep
$v_1(t)=v(t)$, on the right use $v_2(t)=-v(L-t)$.
The two functions are independent in the spaces
$H^1(0,d)$ with value zero at zero, $d=l,r$. A zero length
interval contributes no function. These coordinates are bijective
by solving the first order equations for the primitives. Write
$$
 B_d(v,v)=\int_0^d(v'^2-v^2/4),\quad
 f_d^a(v)=v(d)+a\int_0^d e^{a(d-t)/2}v(t)dt,\quad a=\pm1 .
$$
Integration by parts gives
$$
 M=e^{s/2}\int e^{-x/2}u=f_l^+(v_1)+f_r^-(v_2),\qquad
 N=e^{-s/2}\int e^{x/2}h_s=f_l^-(v_1)+f_r^+(v_2).
$$
The opposite rescalings cancel. The dissipation is
$B_l+B_r-\alpha MN$, with $B_d$ polarized in what follows.
The metric itself is positive and equivalent to the uncorrected
metric exactly when $\alpha L<1$.

## 2. An exact two-functional determinant

When $\cos(d/2)\ne0$, the representer solving
$B_d(q_a,v)=f_d^a(v)$ is
$$
 q_a(t)=2a\left[
 \frac{e^{ad/2}\cos((d-t)/2)}{\cos(d/2)}
 -e^{a(d-t)/2}\right].
$$
Indeed $q_a(0)=0$, $q_a'(d)=1$ and
$-q_a''-q_a/4=a e^{a(d-t)/2}$.
Direct integration with $T_d=\tan(d/2)$ gives
$$
 f_d^a(q_a)=2e^{ad}T_d,\qquad
 f_d^{-a}(q_a)=2(d-T_d).
$$
For example use
$\int_0^d e^{at/2}\cos(t/2)dt
 =e^{ad/2}(a\cos(d/2)+\sin(d/2))-a$.

For the direct sum the representer matrix has entries
$$
 K_{MM}=2(e^l T_l+e^{-r}T_r),\quad
 K_{NN}=2(e^{-l}T_l+e^r T_r),\quad
 K_{MN}=2(L-T_l-T_r).
$$
A null vector of the polarized form solves
$B(v,\cdot)=\alpha(N(v)M(\cdot)+M(v)N(\cdot))/2$.
Substitution gives determinant
$(1-\alpha K_{MN}/2)^2-\alpha^2 K_{MM}K_{NN}/4$.
Multiply by $\cos(l/2)\cos(r/2)$, put $b=1-\alpha L$,
$z=L/2$, and simplify. The result is
$$
 \mathcal D=b^2\cos z+2\alpha b\sin z+
 [b^2-4\alpha^2\sinh^2 z]\sin(l/2)\sin(r/2). \tag{2}
$$

This is an exact singularity test even when a cosine vanishes.
To see it, keep the two unknown moment values $M,N$ and two
homogeneous coefficients $c_1,c_2$. On a component of length $d$
where the signs for $M,N$ are $a,-a$, use the general solution
satisfying the required derivative at $d$,
$$
 v(t)=c_i\cos((d-t)/2)
 -\alpha a\left(N e^{a(d-t)/2}-M e^{-a(d-t)/2}\right).
$$
Impose $v(0)=0$ on both components and then the two moment
definitions with the unknowns on the left. The four equations
have continuous entries. Eliminating the first two coefficients
when possible gives exactly the determinant above multiplied
by the two cosines, hence (2) everywhere by continuity.
A zero length component merely fixes its coefficient and
contributes zero to the moments. A nonzero solution cannot
represent the zero pair of functions, since then both moments
and both coefficients would vanish.

## 3. Coercivity throughout the range

With (1), $b=2\alpha\sinh z$ and (2) reduces for every split to
$$
 \mathcal D=b^2(\cos z+\sin z/\sinh z).
$$
This is positive up to $z_*$. On $(\pi/2,\pi)$ its only zero
satisfies $-\tan z=\sinh z$, equivalently $\cos z=-1/\cosh z$.
For fixed split fraction $s/L$ vary $L$ continuously from zero
using (1). On the unitarily rescaled $u$ space the symmetric
operator of the dissipation is identity plus compact, continuous
in operator norm in both parameters (triangular kernels and the
two rank-one functionals). As $L$ decreases to zero, the limiting
form on $[0,1]$ is $\|u\|^2-(\int u)^2/2$ because $\alpha L\to1/2$.
Thus it starts strictly positive. A first loss of positivity
would give a null vector, since zero is below the essential
spectrum. Equation (2) excludes this. Compactness of the split
fraction interval gives a uniform positive lower bound for each
fixed admissible length. Probability averaging handles every CDF.
The preceding note's insertion into the two energies is unchanged.

## 4. Optimality within this family

If the dissipation is strictly positive at fixed $L,\alpha$,
then (2) must be positive at every split. Indeed restrict to a
shorter log interval $[0,L']$ by extending $u$ by zero, keeping
the split in that interval. The output $h_s$ is zero to the
right of $L'$ by its right-hand integral formula. Thus the same
metric parameter gives positivity at all shorter lengths, and
the determinant cannot change sign from its limit one at zero
for fixed $\alpha$.

It suffices therefore to rule out $L=2z_*$. Here $b>0$.
Put $x=\alpha/b$. At an endpoint split positivity requires
$\cos z_*+2x\sin z_*>0$, so $x>x_0=1/(2\sinh z_*)$.
At the midpoint split the determinant divided by $b^2$ is
$$
 \cos z_*+2x\sin z_*+
 (1-4x^2\sinh^2 z_*)\sin^2(z_*/2).
$$
It vanishes at $x_0$ and its derivative there is
$2\sin z_*-4\sinh z_*\sin^2(z_*/2)<0$, since
$\sinh z_*>\cot(z_*/2)$. Strict concavity rules out all $x>x_0$.
This proves the sharp limit for the stated family only. It does
not imply failure of uniqueness at larger contrasts, or rule out
more general nonlocal metrics.

This is an analytical calculation, not a Lean certificate.
The unrestricted (H), (L), (C) objective remains open.
