# Crossing the sharp rank-one threshold by detecting the interior jump

This extends [the exact rank-one calculation](EXACT_RANK_ONE_THRESHOLD.md).
Write $L_*=2z_*$ for its critical log contrast, with
$\cos z_*\cosh z_*=-1$ and $\pi/2<z_*<\pi$.
There exists $\delta>0$ such that the path theorem of
[cumulative thresholds](CUMULATIVE_MULTIPLIER_ENERGY.md) holds for
$\log(M/m)<L_*+\delta$ with all its other hypotheses unchanged.
The gain is strict but not quantified here. A diagonal weight
plus at most four rank-one terms suffices.

The underlying statement is more general: on any fixed positive
interval, a common nonnegative dissipation from a coercive smooth
diagonal metric plus a smooth finite-rank correction can be made
strictly coercive, and then continued to a larger interval.
This is a local continuation theorem. It does not rule out
accumulation of continuation steps at a finite contrast.

## 1. Null pairs are compact and have opposite jumps

Work in the real space $L^2([A,B],dz)$, $0<A<B$. Write
$$
 T_pG=zG-\int_A^z G+\mathbf1_{z\ge p}J,\qquad J=\int_A^B G .
$$
Here $J$ has the opposite sign to $J_0$ in the cumulative note.
Let $Q$ be bounded self-adjoint and coercive, of the form
$M_w+K$, multiplication by a strictly positive smooth weight
plus a symmetric finite-rank operator with smooth kernel. Suppose
$\langle QG,T_pG\rangle\ge0$ for all $G,p$. Put
$S_p=(QT_p+T_p^*Q)/2$. This is multiplication by $zw$ plus a
compact operator continuous in $p$ in operator norm: the varying
part involves the interval indicator continuously in $L^2$.

The set $\mathcal N$ of pairs $(p,G)$ with $\|G\|_2=1$ and
$S_pG=0$ is compact in the strong topology. Indeed any sequence
of unit inputs with dissipation tending to zero has a subsequence
with $p_j\to p$ and $G_j$ weakly convergent. Positivity gives
$\|S_{p_j}G_j\|^2\le\|S_{p_j}\|\langle G_j,S_{p_j}G_j\rangle\to0$.
Compactness of the remainder and invertibility of $M_{zw}$ give
strong convergence. If there are no null pairs this already
proves uniform strict coercivity.

No null pair has $J=0$. Otherwise $T_qG$ is independent of $q$,
so positivity implies $S_qG=0$ at every $q$. Subtracting the
polarized equations shows that the integral of $QG$ on every
subinterval is zero. This contradicts coercivity of $Q$.
Consequently $|J|$ has a strictly positive minimum on $\mathcal N$.

For $A<p<B$ the equation $2S_pG=0$ has the form
$$
 2zwG+w\mathbf1_{z\ge p}J+\text{continuous terms}=0.
$$
Indeed the adjoint Volterra integral is continuous and the
adjoint of the step term is constant in the output variable.
The one-sided jumps (right minus left) are therefore
$$
 [G]_p=-J/(2p),\qquad [T_pG]_p=J/2. \tag{1}
$$
More precisely on the two sides both functions have uniformly
bounded derivatives through order two on all null pairs.
The displayed equation first bounds the sup norm using the
unit $L^2$ norm, bounded integral terms and smooth kernels.
Differentiate on each side once and then twice, using the
previous bound at each step. No inverse interval length enters.

## 2. A correction for the two endpoint operators

Let $P_0$ denote orthogonal projection off constants in $dz$.
For $p=A,B$ one has
$$
 \langle P_0G,T_pG\rangle=\int_A^B z(P_0G)^2dz .
$$
Indeed both operators map constants to constants, and for
$H=P_0G$ the integral of $H(z)\int_A^z H$ is zero.
A constant nonzero input cannot be a null vector at either
endpoint since the corresponding scalar eigenvalues are $B,A$.
Thus this correction is strictly positive on endpoint null pairs.
By compactness it is bounded below by a positive constant on
all null pairs within some fixed distance $2d$ of the endpoints
(take $d$ small; if necessary the assertion is vacuous).

## 3. Two Fourier modes detect all remaining directions

Choose a smooth cutoff $\chi$ compactly supported in $(A,B)$
equal to one at distances at least $2d$ from the endpoints.
Define the nonnegative rank-at-most-two operator $F_k$ by
$$
 \langle F_k G,H\rangle=
 k^2\operatorname{Re}\left[
 \left(\int\chi G e^{ikz}dz\right)
 \overline{\left(\int\chi H e^{ikz}dz\right)}\right].
$$
It is the sum of outer products of $k\chi\cos(kz)$ and
$k\chi\sin(kz)$. For $f=G,T_pG$ on a null pair, integration
by parts on both sides of $p$ gives
$$
 \int\chi f e^{ikz}dz
 =-\chi(p)[f]_p e^{ikp}/(ik)+O(k^{-2}).
$$
The remainder is uniform by Section 1 and a second integration
by parts. At an endpoint the jump term is taken as zero.
By (1) the phase cancels, giving uniformly
$$
 -\langle F_kG,T_pG\rangle=\chi(p)^2 J^2/(4p)+O(k^{-1}).
$$
First choose $D>0$ large enough that the leading term multiplied
by $D$ dominates the possible negative part of the projection
correction by a strict margin on the interior region. Then choose
a single finite $k$ large enough for the remainder to be smaller
than both the interior and endpoint margins. Thus
$R=P_0-D F_k$ satisfies
$\inf_{\mathcal N}\langle RG,T_pG\rangle>0$.

## 4. Strict coercivity and continuation

The compactness argument of Section 1 implies that the correction
remains uniformly positive for all unit inputs with sufficiently
small original dissipation. On the complement its negative cost
is bounded by $\|R\|\sup_p\|T_p\|$. Thus for a sufficiently small
fixed $\epsilon>0$ the metric $Q+\epsilon R$ remains coercive
and its dissipation is uniformly strictly positive. This adds
a constant to the diagonal and at most three rank-one terms.
The frequency must be fixed before choosing $\epsilon$.

Under unitary affine transport of the interval to $[0,1]$ with
$p=A+\sigma(B-A)$, $T_p$ is multiplication by $A+(B-A)x$
plus $(B-A)$ times the fixed Volterra and step terms. Its norm
varies continuously with the interval endpoints uniformly in
$\sigma$. Transport the corrected metric by the same unitaries.
The strict margin therefore persists on a slightly larger interval.
Averaging in $p$ handles every CDF.

At $B/A=\exp(L_*)$ the preceding rank-one metric is coercive
as a metric and has nonnegative dissipation by continuity from
below. It has one smooth rank-one term and weight $1/z$.
Applying the construction gives the asserted four-term bound
and open enlargement. The interval may first be normalized to
$A=1$ by scaling. Use the earlier theorem for shorter contrasts
and slightly enlarge the actual multiplier range inside the
strict region for the threshold smoothing. The fixed bounded
metric and its coercivity are the only changes in the cumulative
energy calculation. The same proof then gives equality of joint
laws at every date and the separate fixed-mean restart on paths.

This argument supplies neither an explicit lower bound for the
new increment nor a rank-independent continuation margin. In
particular it does not settle arbitrary contrast, degeneracy or
the full existence hypotheses. No Lean check is claimed.
