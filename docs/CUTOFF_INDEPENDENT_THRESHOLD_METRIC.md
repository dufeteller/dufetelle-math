# A cutoff-independent threshold metric from one scalar observation

This is an operator estimate for the normalized price flux, not
a path uniqueness theorem. It addresses simultaneous loss of the
positive lower and finite upper multiplier bounds in the threshold
coercivity step of [finite moment metrics](FINITE_MOMENT_THRESHOLD_METRIC.md).
The construction depends on the value distribution. In particular
it does not contradict the [three-level obstruction](THREE_VALUE_QUADRATIC_OBSTRUCTION.md).

## 1. Statement

Let $\mu$ be a probability on $(0,\infty)$ with CDF $F$. In the
application $\mu$ is the **size-biased** law of $V$ on the reference
slice, namely $\mu(E)=\pi(V1_{\{V\in E\}})/\pi(V)$.
Write $F_0=1_{z\ge1}$, $K=F-F_0$, and
$$
 w(z)=\begin{cases}z^{-q}&z<1,\\z^p&z\ge1,\end{cases}
 \quad q>2,\quad p>0,\qquad
 \|G\|_H^2=\int w G^2,\quad \|G\|_D^2=\int zwG^2 .
$$
On each $[a,b]$ with $0<a<1<b<\infty$, use these norms restricted
to the interval, and set
$$
 JG=\int_a^b G,\qquad T_FG=zG-\int_a^z G+F(z)JG .
$$
Suppose
$$
 B^2=\int_0^\infty \frac{w(z)}z |K(z)|^2 dz<\infty,\qquad
 \mu([1/L,L])\ge\theta>0,\quad L>1. \tag{1}
$$
There is a symmetric form $Q_{a,b}$ with
$$
 \|G\|_H^2\le Q_{a,b}(G,G)\le C\|G\|_H^2,\qquad
 Q_{a,b}(G,T_FG)\ge c\|G\|_D^2 . \tag{2}
$$
The constants depend only on $p,q,B,L,\theta$, not the endpoints.
The right-hand norm is the natural **degenerate** dissipation;
it does not dominate $H$ uniformly near zero.

## 2. A split operator with no loss at the ends

Put $T_0=T_{F_0}$, so $T_F=T_0+KJ$. On the left $T_0G$
is $zG-\int_a^zG$ and on the right it is $zG+\int_z^bG$.
Let $U(z)=\int_a^zG$ on the left. Integration by parts gives
$$
 \int_a^1 z^{-q-1} U^2
 =-U(1)^2/q+(2/q)\int_a^1 z^{-q}UG .
$$
By Cauchy–Schwarz the square root of the left side is bounded
by $2\|G\|_D/q$. Consequently the left negative pairing costs
at most $2/q$ of its own dissipation. On the right with
$U(z)=\int_z^bG$, the additional pairing is
$U(1)^2/2+(p/2)\int_1^b z^{p-1}U^2\ge0$.
Thus $\langle G,T_0G\rangle_H\ge c_0\|G\|_D^2$,
$c_0=1-2/q$. Also
$$
 |JG|^2\le (1/q+1/p)\|G\|_D^2,\quad
 |\langle G,K\rangle_H|\le B\|G\|_D.
$$

## 3. A scalar transfer bound independent of the cutoffs

For this section work on a finite interval. Restricting $F$
there amounts to clipping the random value to $[a,b]$, giving
a probability $\mu_{a,b}$, since endpoint CDF values on singletons
do not affect the operator. The spectrum of $T_F$ is contained
in $[a,b]$ by Section 1 of the finite moment note. Thus
$e^{-tT_F}$ decays exponentially for each fixed interval;
no uniform decay rate is invoked.

For complex $\lambda=i\omega$ and $R_0=(\lambda+T_0)^{-1}$,
integration of the primitive equation yields
$$
 J R_0 f=(1+\lambda)\int_a^b\frac{f(z)}{(z+\lambda)^2}dz .
$$
Consequently
$$
 1+J R_0 K=(1+\lambda)\int\frac{d\mu_{a,b}(v)}{v+\lambda}.
$$
Indeed integrate the indicator representation of the CDF,
subtracting the same expression for the point mass at one.
The real part of $(1+i\omega)/(v+i\omega)$ is
$(v+\omega^2)/(v^2+\omega^2)$, at least $\min(1,1/v)$.
Clipping preserves the mass in $[1/L,L]$ since $a<1<b$.
The real part of the transfer denominator is therefore at
least $\theta/L$ at **every frequency**. The rank-one equation gives
$$
 J(i\omega+T_F)^{-1}G
 =\frac{J(i\omega+T_0)^{-1}G}{1+J(i\omega+T_0)^{-1}K}.
$$
By Plancherel applied to the scalar trajectories extended by zero
to negative times, followed by the free energy inequality,
$$
 \int_0^\infty |J e^{-tT_F}G|^2dt
 \le (L/\theta)^2\int_0^\infty |J e^{-tT_0}G|^2dt
 \le (L/\theta)^2\frac{1/q+1/p}{2c_0}\|G\|_H^2 . \tag{3}
$$
The auxiliary time $t$ here is unrelated to physical SDE time.

## 4. Correct the energy only by the observed output

Define $P(G,H')=\int_0^\infty (Je^{-tT_F}G)(Je^{-tT_F}H')dt$.
By (3) this is a uniformly bounded positive form. Differentiation
of the square gives $P(G,T_FG)=|JG|^2/2$. Thus
$$
 Q_{a,b}=\langle\cdot,\cdot\rangle_H+(B^2/c_0)P
$$
satisfies (2) with $c=c_0/2$ by Young's inequality on the single
product $B\|G\|_D |JG|$. This avoids the inverse of the smallest
multiplier in the usual full Lyapunov integral.

## 5. Infinite interval and moment tests

If in addition $K\in H$, there exists a form on the entire
half-line satisfying (2) for compactly supported $G\in H$
supported away from zero, with $T_F$ defined by the full integrals.
Indeed extend each metric by the identity outside $[1/n,n]$ in
the orthogonal sum of the weighted spaces. Uniform boundedness
and separability give a weak operator subsequential limit.
For each such $G$, $T_0G$ is supported inside a compact interval
containing the support and one. Thus the finite outputs extended
by zero converge strongly in $H$ to $T_FG=T_0G+KJG$.
This proves both inequalities in the limit. The same pairing
bound passes to limits in the joint $H,D,T_F$ graph norms.
No physical differentiability of a subsequential limit follows.

For instance let $n=\pi(V)>0$ and suppose
$\pi(V^{-\gamma})/n$ and $\pi(V^{1+\eta})/n$ are bounded for
$\gamma>0$, $\eta>0$. Then
$$
 F(z)\le z^{1+\gamma}\pi(V^{-\gamma})/n,\qquad
 1-F(z)\le z^{-\eta}\pi(V^{1+\eta})/n .
$$
These imply the mass condition for a sufficiently large $L$
and (1) for $2<q<2+2\gamma$, $0<p<2\eta$.
For $K\in H$ choose also $p<2\eta-1$, possible for $\eta>1/2$.
For a multiplier proportional to the factor, the tests concern
conditional negative and positive moments, not merely their
unconditional counterparts.

The remaining analytic issues include the variation of the metric
with the physical law, approximation in the singular threshold
weights, control of the unbounded price and mixed fluxes, and
derivation of any needed conditional moment bounds. This calculation
does not prove Heston–LSV uniqueness or the general (H), (L), (C)
claim. It is not Lean certified.
