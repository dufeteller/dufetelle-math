# Absorb high multiplier variance by the conditional mean in Gaussian price wings

Use [nonconcentrating strip Fisher](NONCONCENTRATING_FISHER_VARIANCE.md)
with the joint point and bounded elliptic assumptions there. Specialize
to a deterministic measurable uniformly positive bounded target $a(t)$.
Take $V$ bounded above and away from zero, with bounded derivatives
through one in time and two in space, including mixed spatial derivatives.
**Delete the small multiplier dispersion assumption.** The nonlinear
path laws still agree. The additional Fisher modulus is retained.

## 1. An intrinsic conditional moment with a favorable derivative

Write $R=(1+(x-x_0)^2/t)^{1/2}$, and take a fixed nonnegative
smooth bump $\chi$ supported in $[-1,1]$, positive on the middle
half. Use $\chi_{t,x}(l)=\chi((l-x)R/\sqrt t)$. Write $M_f$
for the joint expectation of $\chi_{t,x}(X_t) f(t,X_t,Y_t)$ divided
by the expectation of the bump. Set $m=M_V$ and $B=M_{V^2}-m^2$.
The price density is Gaussian with variance $A=\int_0^t a$ and
mean $x_0-A/2$, so the bump window has uniform doubling.

For $f=V,V^2$, let $n_f(l)=\pi_{t,l}(f(t,l,\cdot))$ and
$C_f(l)=\operatorname{Cov}_{\pi_{t,l}}(V,f)/n_V(l)$.
The spatial Fisher trace gives a total variation distance at most
$C R^{-1/2}$ across the bump, hence the same oscillation bound
for $n_f,C_f$ (including variation in $l$ of the coefficients).
In particular $B$ differs from the conditional variance throughout
the bump by $O(R^{-1/2})$. Differentiating the normalized bump in
its center, using cancellation of constants, gives
$$
 |\partial_x m|+|\partial_x B|\le C R^{1/2}/\sqrt t .
$$

For the time derivative the weak equation and quotient rule give
$$
 \partial_t M_f=\frac{a(t)}2
 \frac{\int q(\chi_{t,x}''-\chi_{t,x}')}{\int q\chi_{t,x}} C_f(x)
 +O(R^{3/2}/t).
$$
Indeed the exact bracket multiplying the price derivatives is
$n_f(l)-M_f+C_f(l)$. Replacing it by $C_f(x)$ costs at most
$C R^{-1/2}$ times $C R^2/t$ by doubling. A single bump derivative
from differentiating the test or the mixed flux costs $C R/\sqrt t$.
The moving radius costs $C/t$ and the remaining generator terms
are bounded. These formulas hold almost everywhere with locally
Lipschitz representatives on positive strips. Moving derivatives
are justified directly by Itô on the time-dependent tests.

Integration by parts against the Gaussian expresses the quotient
as a bump average of
$(l-x_0)^2/A^2-1/A-1/4$. Thus its product with $a/2$ is bounded
in absolute value by $C R^2/t$ and bounded below by
$c R^2/t-C/t$. Since
$C_{V^2}-2n_V C_V=\pi((V-n_V)^3)/n_V$,
bounded contrast gives
$$
 t m_t\ge c R^2 B-C R^{3/2},\qquad
 t|B_t|\le C R^2 B+C R^{3/2}. \tag{1}
$$
These are dynamical estimates, not static concentration bounds.

## 2. Two past averages and a variance switch

Use the construction of the linked note with the same floor mass
$\eta$, $S=N+R$ and spatial width $M\sqrt t/S$ for both averages.
Choose two normalized time kernels on $0<s<t$ proportional to
$(1+(t-s)\lambda_i S^2/t)^{-4}$, with fixed
$0<\lambda_L<1<\lambda_F$. Denote the resulting floored probability
densities by $r_L,r_F$. They are mutually comparable with a constant
depending on the ratio of the two parameters, since their normalized
kernels are and the spatial kernels and floors coincide.

Here are the precise approximation requirements from the linked proof.
Choose a sufficiently small fixed chi-square tolerance for flux
absorption and then a small floor mass. For any fixed slow rate
$\lambda_L$, the long-window average $r_L$ meets this tolerance
if the multiplier standard deviation is sufficiently small throughout
the comparison bump and dates $t(1-A_L/S^2)\le s\le t$, for some
fixed large $A_L$. Indeed the only dispersion term in the proof
is a normalized price integral over that bump. Choose $A_L$ to
make the omitted kernel mass small, then $M$ large and $N$ large.
The fast average $r_F$ meets the same tolerance everywhere: take
a small fixed $A_F$ using bounded dispersion, then $\lambda_F$
large enough for the discarded mass bound. The same $M,N$ can be
enlarged for both tests. No subsequent smallness of $\lambda_L$
is needed after this choice.

There exists a fixed small $\tau>0$ such that $B(t,x)\le2\tau$
ensures the long-window test for large $R$. In fact (1) integrated
backwards on that window gives
$$
 \sup_s B(s,x)\le C_{A_L}(B(t,x)+R^{-1/2}),
$$
because $R(s,x)$ is comparable to $R$ and $S\ge R$.
The spatial oscillation estimate compares all conditional variances
in the smaller comparison bump to this value (shrink the fixed
bump constant if necessary). For bounded $R$ near zero the same
long-window test holds unconditionally by the scaled absolute
moment bound of [finite branches](FINITE_BRANCH_ENTRANCE.md)
and factor Lipschitz continuity. We work first on a sufficiently
short initial interval.

Take a smooth switch $\theta(B)$ equal to zero up to $\tau$ and
one from $2\tau$ onwards, between zero and one. Put
$r_*=(1-\theta)r_L+\theta r_F$. Convexity of the reciprocal gives
the same chi-square tolerance for $r_*$. By mutual comparability,
the switch costs at most a fixed constant times the derivative
of $B$ on its transition set in the logarithmic derivatives.
The spatial and one-sided temporal estimates of the linked note give
$$
 t|\nabla\log r_*|^2\le C(1+S^2/M^2)+C_* R,\qquad
 -t\partial_t\log r_*\le C(1+\lambda_L S^2)
       + C_*(N^2+R^2 1_{\{B\ge\tau\}}).
$$
Here $C$ is independent of the kernel parameters, and $C_*$
may depend on all fixed choices. In the second inequality the
fast kernel enters only for $B\ge\tau$.

## 3. The scalar compensator

Use the energy weight
$$
 w=\exp(-D m)/r_*
$$
with a constant $D>0$. This is a bounded positive price-time
multiple of the approximate symmetrizer. The entire factor-slice
coercivity argument is unchanged since the multiple is independent
of the factor and multiplies both sides of each slice inequality.
Weight derivatives in the energy identity now give the cost
$\partial_t\log w+C_0(1+|\nabla\log w|^2)$ with $C_0$ determined
by the coefficient bounds and fixed approximation tolerance.
Use (1) and take $Dc\tau>C_*$ to absorb the high-variance term.
The new spatial cost of the multiplier is bounded by $C_D R/t$
since $\sqrt t |m_x|\le C\sqrt R$. Consequently the positive
energy cost times $t$ is bounded above by
$$
 C_1(\lambda_L+M^{-2})R^2+C_{D,*}(1+R^{3/2}).
$$
The leading constant is independent of the kernel choices and $D$.
The sign is used **before** discarding negative terms. The same
bound holds for $t(\partial_t\log w)_+$ plus a fixed multiple of
the squared spatial cost. Polynomial growth, strip chain rules and
initial exponential smallness persist since $m$ is bounded.
The Gaussian tail exponent for the normalized energy can be chosen
independently of $D$ by changing only the prefactor.

Choose $\lambda_L$ small and $M$ sufficiently large for the
[critical threshold](CRITICAL_WEIGHT_RESETS.md), with the other
parameters ordered as above. The lower power $R^{3/2}$ costs an
arbitrarily small quadratic coefficient plus a finite constant.
Thus the initial exponential estimate forces exact equality.
On later strips use only the fast average as in the linked proof,
then apply the fixed-mean path restart.

This removes the dispersion condition for this target subclass.
The price need not have constant variance rate, but its variance
rate is independent of price. The spatial Fisher modulus, smooth
multiplier, joint point and bounded ellipticity assumptions remain
extra. No Lean verification is claimed.
