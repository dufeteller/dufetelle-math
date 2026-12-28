# Time-dependent factor coordinates with arbitrary slope contrast

## Result in original coordinates

Take the hypotheses on the positive factor, target, point price,
correlation, coefficients and unconditional moments of
[the variable boundary theorem](VARIABLE_BOUNDARY.md).
Let $\psi(t,\cdot)$ map $(0,\infty)$ increasingly onto itself with
$\psi(t,0+)=0$. Write $D=y\partial_y$, $J=\psi_y$ and
$E=yJ/\psi$. Assume classical derivatives for the formulas below
($C^{1,3}$ suffices), and uniform bounds
$$
 0<c\le J\le C,\quad |D\log J|+|D^2\log J|\le C,\quad
 |\partial_t\log\psi|+|D\partial_t\log\psi|\le C.
$$
Assume $D\log J,D^2\log J$ tend uniformly to zero at the left endpoint.
Use
$$
 V(t,x,y)=c_0(t,x)\psi(t,y),\qquad 0<c_0(t,x)<\infty
$$
with Borel scaling, assuming the conditional moments are defined
(as usual one may cancel the scale sectionwise). Use the same regular
scale $B$ and impose the [pairwise segment criterion](SEGMENT_COMPARISON.md)
on the conditional laws of $\psi(t,Y)/B$, **not** of $Y/B$.
Then the continuous path laws agree. There is no smallness requirement
on $C/c$. One may further replace $\psi$ by $B\phi_{t,x}(\psi/B)$
under the small perturbation hypothesis of the critical profile proof
in these new coordinates. That residual perturbation is optional.

For example take any nonnegative $C^1$ function $A$ on the finite time
interval and
$$
 \psi(t,y)=y+A(t)y^2/(1+y).
$$
Here $J=1+A(t)(1-(1+y)^{-2})$. The log derivative bounds follow
by differentiation, with both spatial log derivatives of $\log J$
of order $O(y)$ at zero. The slope ratio is $1+A(t)$.
At any section with $A(t)>0$, no constant rescaling and no dilation
of the argument can make the slope tend to one at both ends.
Thus the old log square perturbation integral in the original coordinates
is infinite at that section. This example separates the multiplier
conditions, without asserting the conditional test for a solution.

## An extra drift of linear growth

In the variable boundary proof one may add $z\,a_1(t,z)$ to twice
the drift of its factor $z$ if $a_1$ and $\partial_{\log z}a_1$
are bounded and independent of price. Here $a_1$ is unrelated to
the price target. Write $D_z=\partial_{\log z}$. In the physical
cumulative equation this adds $-a_1 D_z U_j$ to twice the
price primitive evolution. In the first split test integrate against
$U_1,(W-1)U_\lambda$ in physical measure. Integration by parts
differentiates $z a_1$ and the weight, whose log derivative is
bounded by $2W$ in absolute value. The cost is at most $C E_1$
since $E_1$ controls the full $W U_\lambda^2$ integral.

For the Euler tests, $G=TU_j$ gives exactly
$$
 T(a_1 D_z U_j)=a_1 D_z G+p A_p((D_z a_1)G).
$$
Indeed $D_z U_j=(D_z+p)G$. The first term again integrates by
parts in physical measure, with the cutoff derivative supported on
the transition strip. The second term is bounded in the physical
norm with density $z^{-2k}dz$ since conjugation in log coordinates
changes the kernel rate to $p+k-1/2>0$. With the cutoff one uses
the full physical norm of $B G/z$ controlled by $E_1$, and at
restart the norm is the linear energy itself. The added costs are
therefore lower order even for large $a_1$. Exhaustion uses bounded
log derivatives of the auxiliary cutoffs and the same physical
integrability. No derivative in time of $a_1$ occurs.

## Change of factor

Put $z=\psi(t,y)$ and evaluate all right sides at its inverse.
Itô's formula, first on compact subintervals, yields
$$
 \widetilde g=gJE,\qquad
 \widetilde\alpha=J(\alpha+gD\log J),\qquad
 \widetilde f=J f,\qquad
 a_1=2\partial_t\log\psi-2\theta E .
$$
In particular the new variance is $z\widetilde g$, twice the drift
is $\widetilde\alpha+\widetilde f+za_1$, and the correlation is
the old correlation composed with the inverse. The Brownian sign
is unchanged. Since $cy\le z\le Cy$, the unconditional moment
bounds transfer. The spatial log derivative becomes $D_z=E^{-1}D$.
The bounds on $J$ imply two-sided bounds on $E$. Moreover
$$
 \left|J(t,y)-\psi(t,y)/y\right|
 \le \sup_{0<s\le y}|DJ(t,s)|\int_0^1|\log u|du .
$$
Thus $E\to1$ uniformly, and $DE=E(1+D\log J-E)\to0$.
These identities give all the bounded and vanishing log derivative
conditions on $\widetilde g,\widetilde\alpha,\widetilde\rho$.
In particular
$$
 \frac{\widetilde\alpha}{\widetilde g}
 =\frac{\alpha/g+D\log J}{E}
$$
exceeds any fixed number strictly between one and $\nu_*$
sufficiently near zero. The four feedback bounds are preserved by
the product rule since $J$ is price independent, $DJ$ is bounded
and $\sqrt y\le C'\sqrt z$. The additional drift satisfies exactly
the preceding bounds. This checks every changed coefficient.

The price equation is unchanged because the common time-price
scale cancels in the conditional quotient. There is no spatial price
derivative of $\psi$. The comparison therefore identifies the
one-time transformed laws, and the weighted linear restarts identify
the transformed path laws. The inverse coordinate is jointly
continuous by the uniform lower bound on $J$ and continuity in time.
Consequently the inverse path map is Borel on continuous positive
paths, giving equality of the original path laws. Equality of the
one-time laws alone would only justify pulling back those marginals.

This argument leaves the transformed segment test, the scale and
boundary structure as extra hypotheses. It is not a reduction of
arbitrary HLC data to a monotone multiplier.
