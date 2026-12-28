# Unbounded frozen levels without a common dominating density

Consider the [ancient frozen equation](BLOW_UP.md) $P_s=H_{zz}$,
$H=VP/M$, $M=\int V\,dP$ with a fixed positive Borel multiplier.
Allow $V$ arbitrarily close to zero and arbitrarily large. Normalize
the location of the cut to one by dividing $V$ by a fixed constant,
which leaves $H$ unchanged. Write $F(v)=P(V\le v)$ and
$G(v)=H(V\le v)$ at each time and price.

**Theorem.** Assume uniformly almost everywhere on the ancient domain
$$
 E_P[V^{-1}+V^3]\le K,\qquad
 B(G):=3\int_0^1 v^{-4}G(v)^2\,dv+
 \int_1^\infty v(1-G(v))^2\,dv\le 15t^2/16,\qquad 0\le t<1.
$$
Then the full probability kernel is constant almost everywhere.
There is no absolute continuity assumption on the level or factor
laws. The smallness condition is additional to the moment bound.

A sufficient test using only moments and truncated moments is
$$
 \frac{E_P[(V^{-1}-V^2)_+]}{M^2}
 +\frac{E_P[(V^3-V)_+]}{2M}\le15t^2/16 .
$$
Indeed $G(v)^2\le E_P[V^2 1_{V\le v}]/M^2$ by Cauchy-Schwarz,
and $(1-G)^2\le1-G$. Integrate by Tonelli. The bounds on $M$
and $1/M$ throughout follow from the moment assumption.

The [moving cutoff proof](TAIL_CUTOFF.md) lowers the moment requirements and gives a family of tail conditions.

## A noncompact example with room for singular perturbations

For the gamma level law of shape and rate two, $M=1$ and
$G=1-e^{-2v}(1+2v+2v^2)$. Integration by parts bounds the lower
contribution by
$
 -G(1)^2+8\int_0^1 G(v)e^{-2v}\frac{dv}{v}
 \le 8(\log 2-1/2-1/8)<0.56 .
$
Indeed extend the integral to infinity and integrate
$(e^{-2v}-e^{-4v})/v$ by writing it as $\int_2^4 e^{-sv}\,ds$.
The upper contribution is $(2283/128)e^{-4}<0.36$, by integrating
$v(1+2v+2v^2)^2 e^{-4v}$ from one to infinity. The elementary
bounds $\log 2<0.695$ and $e^4>50$ follow from the positive
exponential series. Hence the total is below $0.92<15/16$.
Mix the original level law with any other law whose inverse and third
moments have a fixed common bound. After tilting, the new CDF is a
mixture with the second coefficient uniformly of order the original
mixing fraction, since the means are bounded. The functional $B$ is
convex and bounded on the perturbing family by the moment test above.
Thus sufficiently small mixtures, even with moving atoms, have a common
strict margin. This is a class of admissible sections, not an assertion
that a particular calibrated model has these conditional laws.

## The signed mean term

Take two sections with CDF differences $d=F_1-F_2$, $e=G_1-G_2$,
and put $l=\int_0^1 d$, $u=\int_1^\infty d$, $S=l+u=M_2-M_1$.
With $J(v)=\int_0^v d$ and $U(v)=\int_v^\infty d$ the exact identities are
$$
 M_1 e= v d-J+S G_2\quad(v<1),\qquad
 M_1 e= v d+U-S(1-G_2)\quad(v>1).
$$
They follow by integration of level indicators even for atoms.
Use $w=v^{-3}$ below one and $w=v^2$ above it. Set
$X=\int_0^1 v^{-2}d^2$, $Z=\int_1^\infty v^3d^2$ and $E=X/3+Z$.

Write $B_l=\int_0^1 v^{-3}d(v)J(v)\,dv$ and $Y=\int_0^1 v^{-4}J^2$. Integration by parts and
Young's inequality yield
$$
 2B_l=l^2+3Y,\quad 2B_l\le 2X/3+3Y/2,\qquad
 X-B_l\ge X/3+l^2/2 .
$$
Also $\int_1^\infty v^2 d\,U=u^2/2+\int_1^\infty vU^2$.
The boundary terms vanish since $d=O(v)$ at zero and $O(v^{-3})$
at infinity. In particular $Y\le4X/9$ and
$\int_1^\infty v U^2\le Z$ by Cauchy-Schwarz.

Thus with $Q=E+(l^2+u^2)/2$,
$$
 M_1\int w d e\,dv\ge Q+ST,\qquad
 T=\int_0^1 v^{-3}d G_2-\int_1^\infty v^2 d(1-G_2).
$$
Cauchy-Schwarz gives $3l^2\le X$, $2u^2\le Z$, and
$T^2\le E B(G_2)$. Keeping both boundary terms improves the cost of
the mean to $15 S^2\le16Q$ by $(3l-5u)^2\ge0$. Hence
$$
 M_1\int w d e\,dv\ge (1-t)E,\qquad
 \int (w/v)e^2\,dv\le C E .
$$
The second bound follows by the two exact identities and the primitive
bounds above, using $S^2\le C E$.

## Paying for the unbounded spatial cutoff

One more spatial test is needed only above the cut. Put
$Z_2=\int_1^\infty v^5d^2$. The upper identity gives
$$
 \int_1^\infty v^4 d e\ge c Z_2-C E,\qquad
 \int_1^\infty v^3 e^2\le C(Z_2+E).
$$
Indeed $\int_1^\infty v^4d\,U=u^2/2+2\int_1^\infty v^3 U^2$,
which controls the last integral by $Z_2/4$.
Here $v^2 U(v)\to0$ by the third moment and dominated convergence.
For the normalization error use
$\int_1^\infty v^3(1-G)^2\le C$ and Young's inequality.
To check the borderline integrability, Minkowski gives, for any law
$\mu$ on positive levels and $p>0$,
$$
 \left(\int_1^\infty v^{2p-1}\mu((v,\infty))^2\,dv\right)^{1/2}
 \le E_\mu[V^p]/\sqrt{2p}.
$$
Apply it with $p=3$ for $P$ and $p=2$ for $H$.
The lower counterpart with $v^{-2p-1}$ and $E_\mu[V^{-p}]$
follows by inversion, with atoms irrelevant for Lebesgue integration.
In particular $\int_0^1 wF^2$ is bounded even at the endpoint $p=1$.

## Passage to ancient rigidity

Use the [backward cylinders and difference tests](LEVEL_METRIC.md).
The centered functions $f=F-1_{v>1}$ and $g=G-1_{v>1}$ solve
$f_s=g_{zz}$ by bounded Borel testing. For a spatial increment $h>0$
let $L_h=\int_z^{z+h} f(s,x)\,dx$. Then $(L_h)_z=d$ and
$(L_h)_s=e_z$ for the corresponding differences. Test first with
$\chi^2 w L_h$ on $Q_{2R}$. The time cutoff costs $C h^2$ before
differentiating the cutoff since $\int w f^2\le C$.
The spatial cross term uses
$|\int w L_h e|\le(\int w v L_h^2)^{1/2}(\int(w/v)e^2)^{1/2}
\le C h\sqrt E$ by the moments. Absorption gives
$\iint_{Q_R}E\le C h^2 R$.

Repeat with weight $v^4 1_{v>1}$. The cross term costs
$C h\sqrt{Z_2+E}$ since $\int_1^\infty v^5 f^2\le C$.
The preceding estimate on a doubled cylinder gives
$\iint_{Q_R} Z_2\le C h^2 R$. Both tests can first be done on compact
level intervals by convolution in time and price, dropping the top
term before passing to the limit. The integrability bounds justify
removing level cutoffs before applying coercivity. By spatial difference
quotients we obtain
$$
 \iint_{Q_R}\int w(1+v)|g_z|^2\,dv\le C R.
$$
Indeed below one $w(1+v)\le2w/v$, and above one it is at most $2v^3$.

Let $J_\tau$ be the backward time average of $g$ and $A,B$ the backward
time differences divided by $\tau$ of $f,g$. Pair $A=(J_\tau)_{zz}$
with $\chi^2 w B$, where $B=(J_\tau)_s$. As in the
[reference-law proof](UNBOUNDED_LEVEL.md), the time cutoff involves
$\int w|(J_\tau)_z|^2$ and the spatial cross term is bounded using
$\int wv|(J_\tau)_z|^2$ and $\int(w/v)B^2\le C\int wv A^2$.
Thus for $R^2>\tau$,
$$
 \iint_{Q_R}\int wv A^2\,dv\le C/R .
$$
Letting $R$ tend to infinity makes $F$ time independent. Therefore
$G$ is time independent and affine in price, hence constant by
boundedness. Inverting the tilt gives a constant level law and mean.
To recover the factor kernel apply the heat argument in the bounded
note to Borel tests supported on $1/n\le V\le n$, then exhaust the
positive finite levels.

## Scope

TailCDF contains the scalar Hardy, boundary, mean and absorption steps.
The weak estimates and moment reductions are analytic. Neither the
uniform tail condition nor the rescaling for unbounded coefficients
is deduced from the original existence hypotheses.
