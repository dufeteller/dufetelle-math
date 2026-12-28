# Counting narrow peaks with the original price target

Keep the bounded model, reference score, matched initial levels,
positive-strip regularity and smooth multiplier assumptions of
[peak duration](PEAK_DURATION.md), with (H). Replace compact mean
equicontinuity by the following gradient bound on each enlarged
compact interval of each open ray, with constants allowed to depend
on the interval:
$$
 |n_x|\le C t^{-\gamma},\qquad 0\le\gamma<1/2.
$$
Assume this bound also with a uniform constant on
$[R/2,2MR]$ on both rays for arbitrarily large common radii $R$,
with $M$ as in [the barrier](SHELL_BARRIER.md). If the unrestricted
growth exponent of [finite price moments](WING_MOMENTS.md) satisfies
$$
 A<1+2(1-2\gamma)/5,
$$
the original one-time and path laws coincide. This does not assume
a width or modulus for the conditional variance, a stronger Mills
ratio, or low contrast on price shells. The numerical condition on
the growth bound is extra and may be restrictive. No estimate here
shows that a specific model meets it.

## A rise of order inverse radius squared

Use outward coordinates and $D=\operatorname{Var}(V\mid X)/n$.
On $[s,3s]$ let $L=C s^{-\gamma}\ge1$ bound the gradient.
Take $t\in[s,2s]$ with $h(t)\le1/t$ and a peak $D(t,x)>d$,
$R\le x\le MR$, $R\ge2$. Write $\ell=s/R$. We work where
$sLR^2$ is sufficiently small depending on $d$. By
[peak width](PEAK_WIDTH.md), on $[x,x+c_d\ell]$ the density
is comparable to $q(t,x)$ and $D\ge d/2$. As in
[ray duration](RAY_DURATION.md) the log density difference
on distances up to $R/2$ is bounded by $C(1+|z-x|/\ell)$.

Use $\phi(v)=\log(1+\exp(Kv))$ with fixed sufficiently large $K$,
$W=\phi((X-x)/\ell)$, $H=\phi''((X-x)/\ell)$.
Write $m_u=E_u W$ and brackets for normalization by $W/m_u$.
At the starting date
$$
 c_d\ell q(t,x)\le m_t\le C R^2\ell q(t,x),\qquad
 \langle |X-x|^j\rangle_t\le C s^j\quad(j=1,2).
$$
Indeed on the left the log density comparison gives moments
bounded by $C\ell^{j+1}q(t,x)$. Beyond distance $R/2$ increase
$K$ to beat the lower density exponent $CR^2/s$ using total
mass one. On the right $W$ is comparable to $1+(X-x)/\ell$.
The original price estimate $Q(t,x)\le Cs q(t,x)$ and the
geometric drop every $Cs$ give the upper mass bound. For the
normalized moments use $E U^{j+1}\le C s^j E U$ and
$E U^j\le C s^j Q(t,x)$ for $U=(X-x)_+$, obtained by integrating
the geometric drop starting from every higher threshold.
These estimates use no drop at scale $\ell$.

For $t\le u\le t+\ell^2$, bounded conditional exponential moments
of $|X_u-X_t|/\ell$ and log Lipschitz continuity of $\phi$ give
$m_u\asymp m_t$ and the same two normalized moment bounds.
Thus $N(u)=\langle V\rangle_u$ differs from $n(u,x)$ by at most
$CsL$, using boundedness off the enlarged shell.

Fix $c=n(t,x)$ and keep this center fixed. Then
$$
 E_u[H(V-c)^2]/m_u\ge c_d'/R^2
$$
throughout this interval for small $sLR^2$. To see this, restrict
the initial states to the peak interval. Conditional on each such
state the expected later $H$ is bounded below by a positive constant
by the displacement second moment bound. The conditional expectation
of $(V_u-V_t)^2$ is at most $C\ell^2$ by Itô and bounded coefficients.
Use $(V_u-c)^2\ge(V_t-c)^2/2-(V_u-V_t)^2$ and boundedness of $H$.
After integrating these initial states, the first term costs at
least a positive constant times $d$ times their probability by
conditional variance. The error is at most $C\ell^2$ times that
same probability. Divide by the upper bound for $m_u$.

If $|N(u)-c|$ stays below $\alpha/R^2$ for a small fixed $\alpha$,
then $E_u[H(n(u,X)-c)^2]/m_u\le C(s^2L^2+\alpha^2/R^4)$
since $H\le CW$. Subtract this from the fixed-center estimate.
The ratio identity of peak duration now gives
$$
 2\ell^2 N'(u)=\langle a(H/W)(D+n-N)\rangle_u+O(\ell)
 \ge c_d''/R^2 .
$$
Here the mean error costs $CsL$. Choose $\alpha$ smaller than
$c_d''/4$ and then $sLR^2$ sufficiently small. Starting within
$\alpha/(4R^2)$ of $c$, the first exit must be upwards and occurs
within $\ell^2$. Thus $n(u,x)-n(t,x)\ge c_d'''/R^2$ at some
such date. This avoids differentiating the center in time.

## Counting and comparison

At a fixed net point use the normalized squared excess moment of
[tail drops](RAY_DROP.md). With only the original drop at scale
$s$, its error from $n$ is $O(sL)$ and its negative derivative
part is bounded by $CsL k_z$ with $\int_s^{3s}k_z\le CR^2/s$.
These follow by the same overshoot calculation there at scale $s$
and the log excess identity. Outside the enlarged shell bounded
differences are also bounded by $CL$ times displacement from the
net point. Total variation is therefore at most $CR^2 L$.
A net with spacing $c_d/(R^2 L)$ has at most $C_d R^3 L$ points.
The rise transfers to one test with size at least $c_d^*/R^2$.
Fubini as in ray duration bounds the fraction of peak starts by
$$
 C_d\left(s^2+(R^3L)(R^2L)R^2\ell^2/s\right)
 \le C_d(s^2+s^{1-2\gamma}R^5).
$$
The first term includes all bad score times. For a fixed compact
interval the proof uses radius parameter one, a fixed positive
enlargement margin and constants depending on the interval.
It yields vanishing slab fractions there as well.

Choose $p>5/(1-2\gamma)$ with $p(A-1)<2$. On all slabs ending
before $R^{-p}$ the error $sLR^2$ and the fraction bound tend
uniformly to zero. Boundedness and then $d\downarrow0$ give the
intermittent variance test on the only possible crossing intervals
by [the time restriction](HAZARD_SHELL.md). The compact conclusion
just proved replaces compact equicontinuity in the final barrier
step. The same entropy contradiction and positive-strip fixed-mean
argument give equality of trajectory laws.

Lean checks scalar fixed-center, recentering, net and counting
inequalities. The probabilistic and analytic steps are not formalized.

[Corrected excess moments](CORRECTED_EXCESS.md) improve the growth threshold and allow spatially Hölder reference means.
