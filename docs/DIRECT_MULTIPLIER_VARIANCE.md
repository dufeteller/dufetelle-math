# Direct multiplier variance, without inverse branches

Use the joint point bounded elliptic SDE of
[one-sided entrance](ONE_SIDED_TUBE_ENTRANCE.md), scalar local doubling
as in [local strip entrance](LOCAL_STRIP_FISHER_ENTRANCE.md), and the
following assumptions on one reference conditional density $\pi$:
$$
 t\int (|\partial_x\sqrt\pi|^2+|\partial_y\sqrt\pi|^2)dy\le C,
 \qquad b(t)=\operatorname*{ess\,sup}_x
 \sqrt{\operatorname{Var}_{\pi(t,x)} V(t,x,\cdot)}\to0
$$
in the essential sense at zero. Then the nonlinear path laws agree.
This trades the averaged Fisher test for a uniform one but needs
neither inverse branches nor concentration of the signed factor,
and no rate for $b$. All time derivatives below can be interpreted
almost everywhere with weakly continuous joint state laws.

## 1. Uniform scaled estimates

Fix a terminal base $(t,x)$, set $R=(1+(x-x_0)^2/t)^{1/2}$,
and use factor units $z=(y-y_0)/\sqrt t$. Write $f_{s,l}$ for
the density in these fixed units at price $l$ and date $s$.
For $t/2\le s\le t$ the Fisher hypothesis gives a uniform supremum
bound by the one-dimensional Sobolev inequality on square roots.
Price shifts of size $h\sqrt t$ and factor translations of size $h$
cost $C|h|$ in both $L^1$ and $L^2$ by the fundamental theorem for
the square roots and the supremum bound. Use continuous spatial
versions at regular dates. The scalar window lower bound and the
averaging proof of Section 1 of [finite branches](FINITE_BRANCH_ENTRANCE.md)
therefore give
$$
 f=f_{t,x}\le C,\qquad
 \int_{|z|>M} f\le C e^{-cM^2}\quad(M>C'R).
$$
This uses no branch hypothesis. It gives the polynomial moment
input with exponent four in [two-weight entrance](TWO_WEIGHT_EXACT_ENTRANCE.md).

## 2. Two controls on the same short clock

Fix $1/2<a<1$, a large constant $A$ and $N\ge1$ to be chosen.
Put $S=N+R$, $h=S^{-a}$. Use the probability convolution kernel
$K_h(z)=c h^{-1}(1+(z/h)^2)^{-3}$, with first two derivatives
bounded by $C h^{-1}K_h,C h^{-2}K_h$. Set $g_s=K_h*f_{s,x}$.
Consider $t(1-A/S^2)\le s\le t$, with $N^2>2A$.

Average $K_h*f_{s,l}$ over price with a fixed smooth bump of radius
$c_0\sqrt t/S$ at $x$, normalized by its price mass, obtaining $G_s$.
Take $c_0$ small for doubling. In both $L^1,L^2$,
$\|G_s-g_s\|\le C/S$. The normalized weak equation gives
$$
 |\partial_s G_s(z)|\le C S^2/t\,[G_s(z)+e_s(z)],
 \qquad \|e_s\|_1+\|e_s\|_2\le C/S . \tag{1}
$$
Indeed after division by the bump mass the absolute first and second
price derivative integrals cost $CS/\sqrt t$ and $CS^2/t$.
Factor derivatives of the kernel cost $C/(h\sqrt t)$ each.
All flux multipliers are bounded. In each positive average replace
$K_h*f_{s,l}$ by $G_s$ plus its absolute deviation, using normalized
absolute bump derivative measures for the errors. Their masses
after the stated scaling are bounded by doubling, and each deviation
has the two claimed norms. The quotient derivative adds only a
multiple of $G_s$. This proves (1) with nonnegative errors.

A second bound follows by keeping the calibrated cancellation in
the pure price term as in [conditional clock](CONDITIONAL_FISHER_CLOCK.md):
$$
 \|\partial_s G_s\|_1\le C S^2/t\,[S^{-1}+b(s)+S^{a-1}] . \tag{2}
$$
For this term the signed factor density inside the price derivative
is the convolution of $(V/n_2)f_{s,l}$ minus $G_s$. Its $L^1$
norm is at most $C(b(s)+1/S)$ by conditional Cauchy–Schwarz.
The mixed and factor terms cost at most $C(S^{1+a}+S^{2a})/t$.
All these arguments use fixed tests in physical coordinates for
the entire comparison window.

Integrating (1) forward and (2) in absolute value gives for earlier
$s$ in that window
$$
 \|(f-C_A g_s)_+\|_2\le C_A(h+S^{-1}),\qquad
 \|f-g_s\|_1\le C_A(h+S^{-1}+S^{a-1}
                       +\operatorname*{ess\,sup}_{[t/2,t]}b).
 \tag{3}
$$
For the first bound use $G_t\le e^{CA}G_s$ plus the integrated
error of norm $O_A(1/S)$ and undo the terminal smoothing.
The key distinction is that the first bound does not pay $b$.

## 3. Past averaging with a controlled one-sided time derivative

Average the actual conditional densities over past dates $0<s<t$
with normalized density proportional to
$(1+(t-s)/d)^{-4}$, $d=t/(\lambda S^2)$.
Here $\lambda>0$ is fixed small, and $N$ is large enough that
$\lambda N^2\ge1$. Also convolve in both spatial coordinates at
width $h\sqrt t$ using the product of the preceding polynomial
kernels. Call the result $r_0$ in physical coordinates. It has
factor mass one. The fraction outside the short window of Section 2
is at most $C(1+\lambda A)^{-3}$. Within the window, price convolution
adds $O(h)$ to both norm errors in (3) by the shift estimate.
Writing $r_*$ for the normalized short-window average in base
factor units, convexity preserves (3) with $g_s$ replaced by $r_*$.

Add a probability floor of mass $\eta$ with physical density
$(\sqrt t S)^{-1}c(1+z^2/S^2)^{-2}$ to $(1-\eta)r_0$.
Call the resulting normalized density $r$, and let $r_b=\sqrt t\,r$
in base coordinates. Choose $A$ so that the discarded fraction
is at most $\eta$. Then $r_b\ge(1-2\eta)r_*$.
To check the chi-square error write $f=f_0+e$ with
$f_0=\min(f,C_A r_*)$, increasing $C_A$ to at least one.
On $|z|\le C'S$, the floor gives
$\int e^2/r_b\le C_\eta S C_A^2(h+S^{-1})^2$.
Outside, the same integral is exponentially small in $S^2$ by
the tail estimate, bounded $f$ and polynomial floor (increase $C'$).
Also
$$
 \int f_0^2/r_b\le(1-2\eta)^{-1}
 \left[1+C_A\|f-r_*\|_1\right]
$$
by $f_0/r_*\le C_A$. Use the triangle inequality in $L^2(1/r_b)$.
Since $1-2a<0$, the required small error $\int f^2/r_b-1$ follows
by choosing $\eta$ small, then $A$ large for fixed $\lambda$,
then $N$ large, then restricting $t$ near zero. No small factor
variance has been used.

For $w=1/r$, differentiation of the kernels gives
$$
 t|\nabla\log w|^2\le C S^{2a},\qquad
 t(\partial_t\log w)_+\le C(1+\lambda S^2).
$$
Indeed $|\nabla\log S|\le C/\sqrt t$, $|\partial_t\log S|\le C/t$.
The polynomial kernels have bounded logarithmic scale derivatives.
The time kernel contributes at worst $4/d+C/t$ to the negative
log derivative of the average; the upper endpoint term is positive
for $r_0$. The normalization is
$d[1-(1+t/d)^{-3}]/3$ with logarithmic derivative $O(1/t)$.
The floor obeys the same bounds. These derivative constants are
independent of $A,N,\lambda,\eta$. On bounded price regions on
positive strips, the density is bounded by kernel normalization,
the floor gives polynomial inverse growth, and spatial translations
are controlled. Time differentiation at the endpoint is legitimate
by local absolute continuity; the positive endpoint term for $r_0$
can be discarded for the upper estimate, or handled by factor
cutoffs. Only the upper log time derivative bound enters the energy estimate.

For the full spatial convolution kernel at fixed base scale,
its endpoint contribution is bounded on compact price regions
by a constant times the inverse floor, hence polynomial in $y$.
For the chain rule one may use higher polynomial weights on those
regions: the Gaussian factor tails from Section 1 and bounded
scaled reference density give all weighted reference square norms,
and the positive-measure recovery of [one-sided entrance](ONE_SIDED_TUBE_ENTRANCE.md)
gives the same local integrability for the comparison density.
Thus polynomial time derivative growth suffices; no uniform bound
on the negative log time derivative is needed.

## 4. Closure and positive-time continuation

Use the [critical energy proof](CRITICAL_WEIGHT_RESETS.md) directly
with $S^{2a}\le C_N+C_\epsilon+\epsilon R^2$. The coefficient of
$R^2$ is at most $C(\epsilon+\lambda)$, with $C$ independent of
the averaging choices. The Gaussian tail exponent of the normalized
energy can be fixed independently of these choices by the universal
factor marginal estimate and the explicit floor, which changes only
polynomial prefactors. Hence choose $\lambda,\epsilon$ sufficiently
small for the positive threshold in that proof before choosing
$A,N$ or the initial time interval. This gives exact equality there.

On any remaining positive strip one may use a new metric.
Choose a short-window constant $A$ sufficiently small, using
$\sup b\le C$ and (2) so that $C_A$ in the domination bound
stays bounded and the integrated variation is at most
$C A(1+\sup b)+C(h+1/S)$ before averaging. Choose $\lambda$
large enough to discard at most $\eta$ outside this window,
then $N$ large. The same chi-square estimate holds. The derivative
cost is now $C_T(1+R^2)/t$, sufficient by ordinary strip Osgood
since the strip is separated from zero. Restart at a positive
date of agreement and apply the fixed-mean cylinder argument.

The result is conditional on uniform spatial Fisher and small
initial multiplier dispersion. It does not infer them from
(H), (L), (C), and does not yet include unbounded contrast or
degenerate diffusion. No Lean verification is claimed.
