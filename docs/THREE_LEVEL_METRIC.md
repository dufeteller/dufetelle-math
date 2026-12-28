# Three levels and narrow bands in the frozen equation

This note gives an exact criterion for uniform secant coercivity in a
constant positive quadratic metric on a three-level simplex. It also
extends the resulting [ancient rigidity](LEVEL_METRIC.md) to sufficiently
narrow bands. These statements concern the frozen equation only.

## Exact criterion

Scale the three ordered levels to $1,r,D=rs$ where $r,s>1$. Set
$\alpha(t)=2\sqrt t/(t-1)$ and $b_*=2\sqrt D/(1+D)$.
A constant positive quadratic metric with uniform positive pairing exists
if and only if for some $0\le b<b_*$,
$$
 (b+\alpha(r)\sqrt{1-b^2})(b+\alpha(s)\sqrt{1-b^2})>1.
$$

Indeed let $p,q$ be the two level probabilities, $d=p-q$, $M_p$ their
first law's mean and $\Phi$ the normalized tilt. Then
$$
 M_p(\Phi(p)-\Phi(q))_i=v_i d_i-\Phi(q)_i\sum_j v_jd_j .
$$
Use coordinates $(d_1,kd_3)$, $k>0$, with metric matrix having unit
diagonals and off-diagonal $b\in(-1,1)$. This parametrizes all positive
metrics up to scale. The matrix acting on the difference is a convex
combination of the following three, listed in order of the tilted vertex,
$$
 r\begin{pmatrix}1&-(s-1)/k\\0&s\end{pmatrix},
 \qquad \operatorname{diag}(1,D),\qquad
 \begin{pmatrix}1&0\\k(r-1)&r\end{pmatrix}.
$$
Testing all directions at every vertex is necessary for a uniform bound.
First take interior $q$ and an arbitrarily small step in the chosen
direction, then pass to a vertex. It is sufficient by convexity and
$1\le M_p\le D$.

For an upper triangular shear with diagonal $1,s$ and entry $-u$,
four times the determinant of its symmetrized pairing is
$4s(1-b^2)-(u-(s-1)b)^2$, with first diagonal one.
For the lower shear the positive entry $u=k(r-1)$ instead gives
$4r(1+bu)-(u+(1+r)b)^2=4r(1-b^2)-(u-(r-1)b)^2$,
and the second diagonal is $r>0$. The diagonal vertex requires
$|b|<b_*$. The shear inequalities become
$$
 |k-b|<\alpha(r)\sqrt{1-b^2},\qquad
 |1/k-b|<\alpha(s)\sqrt{1-b^2}.
$$
Replacing negative $b$ by its absolute value only helps. For positive
half-widths $A,B$ the two upper bounds require $(b+A)(b+B)>1$.
If both upper endpoints exceed one use $k=1$. If $b+A\le1$ choose
$\max(b,1/(b+B))<k<b+A$. The other case follows by inversion.
This proves the criterion.

## Sharp uniform threshold for triples

At fixed $D$ the geometric triple $r=s=m=\sqrt D$ is the hardest.
Indeed $(r-1)(s-1)\le(m-1)^2$, giving
$\alpha(r)\alpha(s)\ge\alpha(m)^2$ and hence
$\alpha(r)+\alpha(s)\ge2\alpha(m)$. For the geometric triple the test
reduces to $\sqrt{(1-b)/(1+b)}<\alpha(m)$.
Taking $b$ up to the open endpoint $b_*$ gives exactly
$$
 (m-1)^2<2\sqrt m(m+1)
 \quad\Longleftrightarrow\quad
 \sqrt m+1/\sqrt m<1+\sqrt5 .
$$
Thus the sharp uniform contrast for this metric question on triples is
$$
 D_*=\left(\frac{1+\sqrt5+\sqrt{(1+\sqrt5)^2-4}}{2}\right)^4
 \simeq69.76275 .
$$
Every triple below it works. At equality the geometric triple loses
uniform strict coercivity. Above it even nonnegative pairing fails for
that triple by the same necessary inequalities with weak signs.
This strengthens the [three-level obstruction](THREE_LEVEL.md) for
positive definite metrics. Any putative universal positive quadratic
metric on signed differences of laws on a full level interval must
pass its restriction to these three atoms if its domain contains them.

Conversely no uniform upper contrast is needed for some triples.
For example choose $D>2$, $r=1+1/D$, $s=D/r$. Then
$\alpha(r)>2D$ and $\alpha(s)>2/\sqrt D$, so $b=0$ suffices.
Two distinct levels of any positive finite ratio always work, since
the scalar tilted high mass has derivative $D/(1+(D-1)p)^2$.

## Stability under thickening

Fix a successful finite set of two or three levels $v_i$ and a common
metric $G$ on zero-sum cluster masses. Allow arbitrary level laws on
the disjoint intervals $I_i=[l_i,u_i]=[v_i-\eta,v_i+\eta]$ for
sufficiently small $\eta>0$. Work in the product Hilbert space of
cluster masses and **unnormalized** within-cluster CDFs in
$\bigoplus_i L^2(I_i,dv)$, using $G$ on mass differences. Extend
$G$ by a positive form in the constant direction if needed. Let
$d_i$ be mass differences and $F_i(x)$ the corresponding differences
of the masses in $[l_i,x]$. Write $N^2=|d|^2+\sum_i\|F_i\|_2^2$.
The signed level moment in a cluster is
$$
 J_i=u_i d_i-\int_{I_i} F_i,\qquad
 |J_i-v_i d_i|\le\eta |d_i|+\sqrt{2\eta}\|F_i\|_2 .
$$
Put $J=\sum_i J_i$. Denote the second tilted cluster masses and
partial masses by $h_i,H_i(x)$ respectively. Multiplying the tilted
differences by the first mean gives the mass and CDF components
$$
 J_i-h_i J,\qquad x F_i(x)-\int_{l_i}^x F_i(w)\,dw-H_i(x)J.
$$
Compare these to the block diagonal map
$(v_i d_i-h_i\sum_j v_j d_j,\ v_i F_i)$.
Its first block is uniformly coercive for every simplex vector $h$,
and its second block has lower bound $\min_i v_i$.
The mass error is $O(\sqrt\eta)N$. For each partial component the
error norm is at most $3\eta\|F_i\|_2+\sqrt{2\eta}|J|$ by
Cauchy-Schwarz and $0\le H_i\le1$. All constants are uniform in the
two laws at fixed centers. Norm equivalence on the mass block and
$|J|\le C N$ give operator error $O(\sqrt\eta)$ in the product norm.
Choose it below half the block coercivity constant. Division by the
first mean preserves uniform coercivity and Lipschitz bounds because
the levels stay in a compact positive interval.

The mass and CDF components satisfy the vector forward equation by
bounded Borel testing as in the [weak estimates](LEVEL_METRIC.md).
Those estimates therefore force all these components to be constant
for an ancient solution. In particular its mean is constant by the
cluster moment formula. The heat argument then recovers the full
factor kernel. This includes arbitrary finite contrast for two
sufficiently narrow bands, with width depending on the centers.

These are restrictions on the level support. In particular a continuous
multiplier on a connected full support cannot span disconnected bands
without taking intermediate values. The proof does not treat an unbounded
range or the initial price singularity. The Lean module ThreeLevelMetric
contains the shear algebra and scaling argument. The classification,
band estimates and PDE consequences are paper arguments.
