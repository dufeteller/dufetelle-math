# Local balance on blocks of length proportional to time

[Squared excess clock](EXCESS_CLOCK.md) gives an alternative using only threshold moment moduli.

## Conditional theorem for the full price hypothesis

Use [the price tail theorem](PRICE_TAIL_H.md) **without its moment
gradient decay hypothesis**. Keep the bounded uniformly elliptic
real-factor setting, smooth bounded multiplier, matching initial
levels, positive-strip regularity and averaged logarithmic reference
score assumptions. The notation is that of [first moment balance](WING_BALANCE.md).
For every $a_*>0$ define
$$
 A(t)=\sup_I t\int_I(|n_x|^2+|w_x|^2)dx,\qquad
 B(t)=\sup_I t\int_I(n_t)_+dx ,
$$
where $I$ ranges over intervals of length $t$ in either ray
$|x-x_0|\ge a_*$. Use weak derivatives. The stated strip assumptions
give local integrability, and countable dense endpoints suffice for
the suprema. Suppose
$$
 \lim_{s\downarrow0}\fint_s^{2s}\min(1,A(t)+B(t))dt=0 .
$$
Then the original trajectory laws agree. These tests are on the
reference law. No spatial decay at infinity is imposed on the
derivatives. The temporal condition is new and one-sided, so this
is an alternative, not a deduction from the old spatial decay test.

For example, uniform wing bounds $|n_x|+|w_x|\le Ct^{-\gamma}$
with $\gamma<1$ and $(n_t)_+\le Ct^{-\beta}$ with $\beta<2$
suffice. The block criterion also permits much larger values on
small subsets. An alternative without $B$ is given below.

## A large variance forces a local increase

Write $D=w-n\ge0$, bounded by a fixed constant. Set
$g=1+|n_x|+|w_x|$ and use the exact identity
$$
 2n_t=J_x+\ell J+\beta n_x+f,\qquad
 J=\beta D+a w_x-2G,\quad \beta=a\ell+a_x+a.
$$
Here $G,f$ are bounded. We work at almost every fixed time. The
identity holds as a spatial distribution there by the strip regularity,
Fubini and a countable dense family of compact tests. In particular
one can then choose a cutoff depending on the point and the time,
without differentiating that cutoff in time.

On an interval of length $r$ on which $D\ge d>0$ take a smooth
cutoff $\psi$ equal to one on the middle half, supported inside,
between zero and one and $|\psi'|\le C/r$. Testing by $\psi^2$
gives
$$
 c_d\int\psi^2\ell^2
 \le 2\int\psi^2 n_t + C_d\left(\int_I g^2+1/r\right).
 \tag{1}
$$
Indeed $|J|\le C(|\ell|+g)$ and
$\ell J+\beta n_x+f\ge a_{\min}d\ell^2-C(|\ell|g+g^2)$.
Absorb the mixed terms, including $2\psi\psi'J$, by Young.
The signed time integral in (1) is intentional.

The [outward probability drop](PRICE_TAIL_H.md) under (H) gives
$\int\psi^2\ell^2\ge c_{a_*}r/t^2$ whenever $r/t$ exceeds a
fixed constant, by using the middle half as the price block.
Consequently
$$
 c_{d,a_*}\le \frac{2t^2}{r}\int\psi^2 n_t
       +C_d\left(\frac{t^2}{r}\int_I g^2+\frac{t^2}{r^2}\right).
 \tag{2}
$$

Fix $d$ first. Choose an integer $M$ so large that $r=Mt$ meets
the block requirement and $C_d/M^2<c_{d,a_*}/4$.
If some point on a ray has $D>2d$, take the interval of length
$Mt$ from it outwards. Splitting into $M$ intervals and using
Cauchy-Schwarz, the oscillation of $D$ is at most
$\sqrt2 M\sqrt{A(t)}$. If $A(t)$ is sufficiently small depending
on $M,d$, the whole interval has $D\ge d$. But the first term
on the right of (2) is at most $2B(t)$ and the gradient term
including the constant in $g$ costs at most $C_d(t^2+A(t))$.
Thus for all sufficiently small times
$$
 \sup_{\rm rays} D>2d\quad\Longrightarrow\quad
 \min(1,A(t)+B(t))\ge \epsilon_{d,a_*}>0 .
$$
Taking slab averages and then letting $d$ decrease to zero proves
vanishing slab averages of the supremum of $D$ by its boundedness.
The variance is $nD$, so the [averaged variance theorem](AVERAGED_VARIANCE.md)
applies. This proves one-time equality followed by path equality.

## Alternative using temporal continuity of the variance ratio

Instead assume $A(t)\to0$ essentially uniformly near zero and, for
every fixed $K>0$,
$$
 \sup_{|x-x_0|\ge a_*,\, t\le u\le t+Kt^2}
 |D(u,x)-D(t,x)|\longrightarrow0 .
$$
Use the continuous strip representatives. No estimate on $n_t$
is imposed in this alternative. If $D(t,x)>3d$ along times tending
to zero, it remains above $2d$ at that price for this time interval.
Fix the same spatial interval of length $Mt$ and the same cutoff
throughout. For small $t$, $t\le u\le2t$, so at most $M+1$
intervals of length $u$ cover it on the ray. The gradient condition
makes $D\ge d$ throughout for almost every such $u$.
Choose $M$ large enough at the outset for $r/u\ge M/2$ and for
the cutoff cost with this ratio. Equation (1) now implies
$\int\psi^2 n_u\,dx\ge c r/t^2$ with $c>0$ independent of $K$
for all sufficiently small $t$ and a.e. $u$ in the interval.
Integrating in time gives an increase at least $cKr$, whereas
boundedness of $n$ permits at most $2\sup V\,r$.
Choosing fixed $K>2\sup V/c$ gives a contradiction.
This proves uniform vanishing of the wing variance in this case.

Neither of these local regularity tests has been established from
(H), (L), (C). The Lean additions isolate the scalar absorption,
oscillation and time integration contradictions only.
