# Comparison with variable factor variance

This extends [weighted tails](WEIGHTED_TAILS.md) and the [fixed rank-one
correction](RANK_ONE.md). The stochastic argument below is analytical.
[VariableDiffusion.lean](../LSV/Calibration/Comparison/VariableDiffusion.lean)
checks the resolvent identity given the product rule and inverse relation,
the lower bound, and the simultaneous choice of shift and strict reserve.

## Statement

Keep (H), point initial price, a common initial law, and the calibrated
price marginal with the same weighted square-density estimate as in the
two notes. On the real factor line let the variance $d=\eta^2$ satisfy

$$
0<d_0\le d(t,x,y)\le d_1,\qquad
|d_x|\le L,\qquad |d_y|\le L'
$$

with uniformly spatially Lipschitz representatives and measurable time
dependence. Let $b$ be bounded and uniformly spatially Lipschitz.
An optional additional summand $\beta(t,y)$ is allowed in the drift
if uniformly Lipschitz in $y$, with $|\beta(t,0)|$ uniformly bounded,
$\int y^2w(y)\,dy<\infty$ and $\beta(\log w)'$ bounded. This includes
linear mean reversion for $w$ proportional to $(1+y^2)^{-2}$.
Write $b$ below for the entire drift.

Use any of the section criteria in the two notes. More explicitly take
the same $w$, bounded normalized $0<v_-\le V\le v_+$ with
$|V_y|\le L_V w$, and a fixed $Q=I-p\Pi$ in $L^2(w\,dy)$, $0\le p<1$.
Require a section lower bound

$$
\langle Q U,J\rangle_w\ge\delta(a/M_1)\int w V U^2\,dy,\qquad \delta>0,
$$

both for common price mass with nonlinear denominators and for arbitrary
masses with common fixed denominator. For example take $p=0$ and
$\delta=1-L_V I/2>0$ from the symmetric criterion, or use the mixture
criterion with its stated reduced constant. All section differentiability
bounds here use locally absolutely continuous representatives in $y$.

For correlation use the **full** profile $C=\eta\rho\sqrt V$ after
normalizing $V$. Put $B=\sup |C|$, $R_*=\sup|\eta\rho|$, take
$|C_y|\le D w$ and $I\ge\sup_{t,x}\int w/V$. Assume

$$
K=R_*+D\sqrt I+BL_V\sqrt I/(2v_-),\qquad K^2<d_0\delta .
$$

At zero correlation these covariance restrictions are automatic.
Then any two such calibrated solutions agree in path law.

## The shifted test

Use $u=e^{x/2}hU$, $j=e^{x/2}hJ$, $h=\sqrt w$, $l=h'/h$.
Let $z=e^{x/2}hZ$ for the tail $Z$ of the covariance flux using the full
$C$ above. The section calculation of the weighted note gives, with
$E_0=\int e^x(a/M_1)\int wVU^2\,dy\,dx$,

$$
\|z\|_2\le K\sqrt{E_0},\qquad
\|u\|_2+\|j\|_2\le C_0\sqrt{E_0}.
$$

Indeed the normalized price flux is $VU$ plus an integral against
$(1_{y<v}-H(y))V'(v)U(v)$ bounded by $L_V\int w|U|$.
The conjugated correction is $\mathcal Q=I-p|h\rangle\langle h|$ in $y$.
All three fields are square integrable in space-time by the marginal
bound. Also $bu$ is square integrable by the optional moment assumption
and the pointwise tail bound $|U|\le 2q_t(x)$.

Writing $P_\lambda=-\partial_{xx}+\lambda^2$ and $D_x=\partial_x-1/2$,
the weak equation is

$$
2u_t=-P_{1/2}j+\partial_y(d u_y)+\partial_y F_1+F_0+
 2D_x(\partial_y z-lz),
\qquad F_1=-2(dl+b)u,\qquad
 F_0=[(dl)_y+dl^2+2b_y+2bl]u.
$$

Indeed the factor term before conjugation is $\partial_y(d U_y)$.
Expand $(\partial_y-l)d(\partial_y-l)u$ in divergence form.
Testing against primitives as in the weighted note is still justified
for linear growth drift since the first derivative of the factor cutoff
is $O(1/n)$ on $n\le |y|\le2n$. No second derivative of $d$ occurs.

Choose $\lambda\ge1$ and put $R=(\partial_x+\lambda)^{-1}$,
$v=Ru$, $A_0=\|v\|_2$, $A_1=\|v_y\|_2$.
Fourier multipliers give $R^*R=P_\lambda^{-1}$,
$\|R\|\le1/\lambda$, $\|D_xR\|\le1$. For any $g\in L^2$,

$$
R(dg)=dRg-R(d_x Rg).
$$

This follows by applying the product rule in $H^1_x$ to $dRg$.
Consequently
$\langle R(dg),Rg\rangle\ge(d_0-L/\lambda)\|Rg\|_2^2$.
Fix the shift so $K^2<\delta(d_0-L/\lambda)$.
The original price term tested against $P_\lambda^{-1}\mathcal Q u$
is $-\langle j,\mathcal Q u\rangle$ plus
$(\lambda^2-1/4)\langle Rj,\mathcal Q v\rangle$.
The latter costs at most $C_\lambda A_0\sqrt{E_0}$. In particular the
shift requires no derivatives of the calibrated denominator or target.

## Justifying the derivative estimate

Convolve only in $y$ with a smooth compactly supported approximate
identity $\phi_n$, denoting this by a subscript $n$. In distributions

$$
(d u_y)_n=d (u_n)_y+e_n,\quad
e_n(y)=\int\phi_n'(y-r)(d(r)-d(y))u(r)\,dr-(d_yu)_n(y).
$$

Young's convolution inequality bounds the error operator on space-time
$L^2$ by $L'(1+\int |r\phi'(r)|\,dr)$ independently of $n$.
On smooth compactly supported inputs both differentiated products converge
to $d u_y$ in $L^2$. Density gives $e_n\to0$ for the original $u$.

For each $n$, $v_n\in L^2_t H^1_x(L^2_y)$ and its time derivative belongs
to $L^2_t H^{-1}_x(L^2_y)$ by the convolved equation after applying $R$.
The Hilbert triple energy identity applies with zero initial trace.
Indeed the initial weak equation extends to spatial Schwartz tests by
the square integrability above, writing $d u_y=(du)_y-d_yu$.
Convolution and the adjoint resolvent preserve these tests. Thus the
continuous $L^2$ trace furnished by the triple agrees with the zero
distributional trace. First test the transformed equation by $v_n$.
The leading factor term contributes at least
$(d_0-L/\lambda)\|(v_n)_y\|_2^2$ on the dissipation side. All remaining
derivative terms cost at most

$$
\|(v_n)_y\|_2(\|R e_n\|_2+\|R(F_1)_n\|_2+2\|z_n\|_2).
$$

The price and undifferentiated terms have uniformly bounded time
integrals by Cauchy-Schwarz, without invoking section positivity on
mollified tails. Absorption gives $v_y\in L^2$ by weak compactness.
Now $(v_n)_y\to v_y$ strongly by convolution. In particular
$R(d(u_n)_y)=d(v_n)_y-R(d_x(v_n)_y)$ converges strongly as well.
Repeat the identity testing against $\mathcal Q v_n$ and pass to the
limit at almost every terminal date. The correction need not commute
with convolution, since $(\mathcal Q v_n)_y=(v_n)_y-p h'\langle h,v_n\rangle_y$.

## Closing the estimate

The extra factor derivative costs at most $C A_0 A_1$ and the extra
mixed derivative costs at most $C A_0\|z\|_2$.
The bounded part of $F_1$ has resolvent norm at most $C A_0$ by the
same product rule in price. For the optional unbounded drift, use
$R(\beta u)=\beta v$. The pairing of $\beta v$ with $v_y$ is
$-\int\beta_y v^2/2$ by cutoff, since $\beta v$ is square integrable
and the cutoff error tends to zero by linear growth.
Its pairing with $h'\langle h,v\rangle_y$ costs at most $C A_0^2$
because $\beta h'$ has uniformly bounded $L^2_y$ norm.
The $F_0$ and $lz$ terms cost at most $C A_0\sqrt{E_0}$.

Thus for $\mathcal E=\langle v,\mathcal Q v\rangle\ge(1-p)A_0^2$
the integrated inequality has principal dissipation

$$
\delta E_0+(d_0-L/\lambda)A_1^2-2K\sqrt{E_0}A_1
\ge c(E_0+A_1^2)
$$

for a common $c>0$. Absorb the remaining terms by Young's inequality
to obtain $\mathcal E(t)+(c/2)\int_0^t(E_0+A_1^2)\le C\int_0^t\mathcal E$
for almost every $t$. Gronwall gives equality of the joint laws at every
date by tail identification and weak continuity. With the common
denominator now fixed, repeat from each observation date for measures
weighted by the same past cylinder indicator. Domination by the original
laws preserves all integrability bounds and the fixed-denominator
criterion covers unequal masses. Induction gives equality of finite
dimensional distributions, hence path laws by continuity.

This does not cover vanishing ellipticity, unbounded variance profiles
or the general correlation regime of the existence hypotheses.
