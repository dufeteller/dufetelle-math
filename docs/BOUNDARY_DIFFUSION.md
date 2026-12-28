# Degenerate factor variance and a measure commutator

This is an alternative to the uniform ellipticity assumption of
[variable diffusion](VARIABLE_DIFFUSION.md). Here the factor coefficients
are independent of price. [BoundaryDiffusion.lean](../LSV/Calibration/Comparison/BoundaryDiffusion.lean)
checks the scalar loss, transfer to the source measure and convergence
of its integral. The PDE and path arguments are analytical.

## Statement and section assumptions

Keep (H), a common initial law with point price, and calibrated solutions
with the same scalar marginal and square-density bound of
[weighted tails](WEIGHTED_TAILS.md). Suppose the continuous factor stays
in an open interval $I$ and solves an SDE with drift $b(t,y)$ and variance
$d(t,y)>0$ there. Take zero correlation. Assume measurable time dependence,
uniform Lipschitz bounds in the factor and at most uniform linear growth
for both coefficients. Extend $d$ nonnegatively and $b$ by constant
continuation at finite ends. There is no uniform lower bound on $d$.

Use full real-line tails, extending the laws by zero outside $I$.
Let $w$ be a positive smooth probability density on the line with

$$
\sup_y (1+|y|)\left(w(y)+|w'(y)|/w(y)\right)<\infty .
$$

For instance one may normalize $(1+y^2)^{-2}$. Let $Q=I-p\Pi$ with
$\Pi$ averaging against $w$ and $0\le p<1$. Use the bounded positive
normalized multipliers and the two price section bounds from the variable
diffusion note on the **extended line**, including
$\langle Q U,J\rangle_w\ge\delta(a/M_1)\int w V U^2$.
It suffices that the multiplier be the restriction of any of the admissible
full-line profiles in [the mixture result](RANK_ONE.md). The values outside
the factor interval do not enter the SDE. They permit integration by parts
on the entire line, including for the different masses in the cylinder step.

Then the calibrated solutions have the same path law. For example the
factor may have $d(t,y)=\sigma(t)^2y$, $b(t,y)=m(t)-k(t)y$ on $(0,\infty)$
with bounded parameters and $\sigma(t)>0$, provided the solutions stay in
that interval. This example concerns bounded multipliers, not $V=y$.

## Differentiating the tail as a measure

Write $u=e^{x/2}U$, $j=e^{x/2}J$, without conjugation by $\sqrt w$.
All spatial norms and inner products below use $dx\,w(y)dy$ unless
specified. With $P=-\partial_{xx}+1/4$ and $R=(\partial_x+1/2)^{-1}$,
set $v=Ru$. The transformed weak equation is

$$
2v_t=-P Rj+\partial_y(d v_y)-2b v_y .
$$

Indeed $U_y$ is minus the signed difference of the two sections.
Testing the SDE against primitives of compact tests gives the equation
on the whole line without an endpoint term. At infinity derivatives of
cutoffs have size $O(1/n)$ and $O(1/n^2)$ on the annulus of radius $n$,
which suffices by linear growth and finite mass. The price resolvent
commutes with both factor coefficients. Its convolution kernel is
$1_{x>0} e^{-x/2}$ and $R^*R=P^{-1}$.

At each time and price the variation of $v_y$ is dominated by the positive
measure $\mu=R[e^{x/2}(p_1+p_2)]$ in the factor, where $p_i$ are the
joint sections. Write $N=\mu(\mathbb R)$, so $|v|\le N$ and
$N\le 2R(e^{x/2}q_t)$ for the original or cylinder-weighted laws.
Thus $N\in L^2(dt\,dx)$ and $\mu$ is concentrated on $I$.
In particular $d(t,\cdot)>0$ almost everywhere for this measure.
These facts follow by positivity, Fubini and the scalar marginal estimate.

## Commutator at the boundary

Smooth only in $y$ with a nonnegative smooth probability kernel
$\phi_\epsilon$ supported on $[-\epsilon,\epsilon]$, bounded by
$C/\epsilon$, $0<\epsilon<1$. Write

$$
g=(v_\epsilon)_y,\quad m=\phi_\epsilon*\mu,\quad
e=(d v_y)_\epsilon-dg .
$$

Then $|g|\le m$, $\epsilon m\le CN$, $|e|\le L\epsilon m$, where
$L\ge1$ bounds the Lipschitz constants. At an evaluation point $y$ the
scalar estimate and source transfer give

$$
|ge|\le \tfrac12 d(t,y)g^2+
2 L^2 C N(L+1)\int
\frac{\epsilon}{d(t,r)+\epsilon}\phi_\epsilon(y-r)\,\mu(dr).
$$

Indeed multiply the excess over $d g^2/2$ by $d+\epsilon$, use
$d|ge|\le d^2g^2/2+e^2/2$ and $\epsilon m\le CN$, and transfer the
denominator using $d(t,r)+\epsilon\le(L+1)(d(t,y)+\epsilon)$ on the support.
After integration in $w(y)dy$ the error is bounded by a constant times

$$
N\int\frac{\epsilon}{d(t,r)+\epsilon}\,\mu(dr).
$$

This tends to zero by dominated convergence at the source, then in
$dt\,dx$ by domination by $N^2$. No inverse moment of $d$ enters this step.
Also $|e|\le L\epsilon m$ gives
$\int |e|w\,dy\le C'\epsilon N$, and the analogous drift error
$f=(b v_y)_\epsilon-bg$ satisfies the same estimate.

## Energy and initial trace

Test the smoothed equation by $Qv_\epsilon$ with weight $w$.
For rigor first insert a smooth cutoff $\chi_n(y)$ equal to one on
$[-n,n]$ and zero beyond $2n$, with derivative bounded by $C/n$.
Use the symmetric test
$\chi_n v_\epsilon-p\chi_n\int\chi_n v_\epsilon w$.
On bounded factor sets the smoothed fields belong to the price Hilbert
triple $H^1_x,L^2_x,H^{-1}_x$ (with the factor variable in local $L^2$). Indeed
$R$ gains one derivative, $P R$ loses one, and local smoothed measure
terms and their factor derivatives are bounded by constants times $N$.
The weak equation up to the initial time extends to Schwartz price tests
by cutoff and the stated integrability. This gives zero trace in the
triple for the difference and justifies the time pairing. For fixed
$\epsilon$, $|g|\le CN/\epsilon$, $\int m\,dy=N$, $|v_\epsilon|\le N$.
Hence all factor terms pass to the limit by the weight and growth bounds.
Cutoff derivative errors vanish by the same bounds and dominated convergence.
The price pairing is $\langle j_\epsilon,Q u_\epsilon\rangle$ since
$R^*PR=I$ and all factor tests commute with price operators.

The factor diffusion term is
$-\int (dg+e)(wg+w' Qv_\epsilon)$ in unweighted spatial integration.
The commutator leaves half the dissipation. The term involving $d w'$
costs at most a quarter of $\int d g^2 w$ plus $C\|v_\epsilon\|^2$
since $d(w'/w)^2$ is bounded. The $e w'$ error has time integral
$O(\epsilon\int N^2)$ by the preceding estimates. For the drift use

$$
-2\int b w g Qv_\epsilon\,dy
=\int (bw)'v_\epsilon^2\,dy
-2p\left(\int w v_\epsilon\,dy\right)\int (bw)'v_\epsilon\,dy .
$$

Here $|(bw)'|\le Cw$ and the boundary terms vanish by the decay of
$bw$ (integrability and bounded logarithmic derivative on relative
intervals imply $|y|w(y)\to0$). The drift error with $f$ vanishes as
above. Dropping the remaining nonnegative dissipation therefore yields

$$
\langle v_\epsilon,Qv_\epsilon\rangle(t)
+\int_0^t\langle j_\epsilon,Q u_\epsilon\rangle\,ds
\le C\int_0^t\|v_\epsilon\|^2\,ds+o(1).
$$

The tails converge after smoothing at almost every factor point by bounded
variation, with square-integrable majorants from the price marginal and
$N$. Pass to the limit first, then use the section inequality.
Gronwall and $Q\ge(1-p)I$ give $v=0$, hence $u=0$. Tail identification
and weak continuity yield equality of joint laws at every date.

Once denominators agree almost everywhere, repeat for measures weighted
by the same past cylinder indicator starting at the last observation date.
The initial weighted laws agree by induction. Below a finite left endpoint
the tail can be a nonzero constant in the factor variable. The full-line
test keeps that contribution and requires no boundary trace of zero.
The fixed-denominator section inequality applies. Induction now gives the
finite-dimensional laws and continuity gives the path law.
