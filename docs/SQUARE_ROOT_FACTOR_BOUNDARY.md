# A square-root factor boundary in the cumulative multiplier proof

This extension concerns the **factor diffusion**, not a vanishing
or unbounded price multiplier. It applies to both the
[conditional-test-free contrast range](THRESHOLD_JUMP_CORRECTION.md)
and [arbitrary finite contrast with the moment test](FINITE_MOMENT_THRESHOLD_METRIC.md).

## 1. Setting

In [cumulative energy](CUMULATIVE_MULTIPLIER_ENERGY.md) keep the
price hypotheses, arbitrary common initial factor law now on
$[0,\infty)$, deterministic initial price, and correlation gap.
Use an autonomous nonnegative factor with unique law from every
starting point and bounded coefficients $b,s$, $A=s^2$.
Assume $b,A$ uniformly Lipschitz in the factor, $s$ uniformly
Lipschitz away from zero and, near zero,
$$
 s(t,y)=\sqrt y\,\sigma(t,y),\quad
 0<c\le\sigma\le C,\quad |\sigma_y|\le C,\qquad
 \inf_t 2b(t,0)/\sigma(t,0)^2>1/2. \tag{1}
$$
Assume also $s$ continuously differentiable in the interior with
the indicated bounds, or use weak derivatives there.
Use a multiplier $0<m\le V\le M$ with bounded first derivatives
in time and price and bounded first two factor derivatives, with
the classical regularity for the moment generator tests. Assume
$V-c_\infty(t,x)$ and its first derivatives decay uniformly
exponentially at infinity for some bounded Lipschitz $c_\infty$
in $[m,M]$. The respective parent conclusions hold.

All estimates below are in the nonnegative coordinate. One can
first change coordinates by an invertible factor map as in
Section 6. In particular the bounded drift assumption in these
coordinates allows mean reversion of linear growth in the original
factor.

## 2. Occupation at the boundary

Choose $1/2<p<\min(1,\inf_t 2b(t,0)/\sigma(t,0)^2)$.
Then
$$
 E\int_0^T 1_{\{Y_t\le1\}}Y_t^{-p}dt<\infty . \tag{2}
$$
Use a bounded smooth cutoff of $(y+\delta)^{1-p}$ equal to
this function near zero and zero beyond two. Near zero its
generator is
$(1-p)(y+\delta)^{-p}(b-pA/(2(y+\delta)))$,
bounded below by a positive multiple of $(y+\delta)^{-p}$
uniformly for small $\delta$. The negative part elsewhere is
uniformly bounded. Itô and monotone convergence prove (2),
including for an initial atom at zero. In particular there is
no factor atom at zero for almost every date.

## 3. The one-sided resolvent in the singular weight

Extend measures by zero to the negative half-line. Use the
[one-sided resolvent](DEGENERATE_FACTOR_RESOLVENT.md) of length
$e$, with $U=SP$, $D=Sd=-U_x$ and notation of that note.
Take a smooth positive nonincreasing weight $w$ on $(0,\infty)$
equal to $y^{-1/2}$ near zero and one for $y\ge1$.
Write $\|\cdot\|_w$ for the factor norm with this weight.
Right translation is contractive and hence so is $S$.
A finite measure of variation one gives
$$
 \|S\mu\|_w\le C e^{-3/4}
$$
by Minkowski and integration of the squared kernel at the origin.
Here and below powers of $e$ refer to the smoothing length.

Use (1) of the one-sided note. For the price term its commutator
costs $O(e)\|D\|_w$. As before $|J-J_0|\le Ce\|D\|_w$,
$|J_0|\le C\|D\|_w$, subtracting the constant at infinity.
The base rank error from replacing $J$ by $J_0$ therefore
costs $O(e^{1/4})\|D\|_w$ in flux norm.

For $m_0=\rho s\sqrt{kV}$ the mixed leading derivative is
$$
 \partial_y S(m_0 d)=m_0 D_y+S(m_0' D).
$$
The second term costs $C_e\|D\|_w$: near zero use
$\int_0^1 y^{-1/2}|D|dy\le C\|D\|_w$ and the measure bound;
elsewhere use contraction. The identity follows from the BV
product rule since $m_0$ is absolutely continuous down to zero.
In the pairing with $wU$ the first term integrates by parts
to give the usual mixed square term and a remainder involving
$(wm_0)'UD$. Crucially $w s=\sigma$ near zero, so
$|(wm_0)'|\le C w$. There is no singular loss from this term.

For the mixed rank term write it as $J S(s\nu)$ with
$\|\nu\|_{\rm TV}\le C$. Then
$$
 S(s\nu)=s S\nu-e S(s'S\nu).
$$
The derivative of the last term is $s'S\nu-S(s'S\nu)$
with the sign appropriate to the displayed subtraction.
Its convolution part costs $C_e$ by the preceding measure bound.
The other part paired with $wU$ costs at most
$$
 C\|1_{y<y_*}U/\sqrt y\|_w\|S\nu\|_w+C\|U\|_w\|S\nu\|_w
$$
for a fixed small $y_*>0$. Pairing $s S\nu$ with $(wU)_y$
adds the same bound and $C\|sU_y\|_w\|S\nu\|_w$.
Thus the singular rank terms cost arbitrarily small fractions
of the gradient and boundary dissipations below plus
$C e^{-3/2}|J|^2$. Terms bounded by $C_e|J|\|U\|_w$ are lower
order by Young. The estimate of $J-J_0$ makes the replacement
error in this squared cost $O(e^{1/2})\|D\|_w^2$.

## 4. Drift and diffusion, including the cutoff limit

The factor divergence flux is
$$
 A U_y-2 bU+ S(A' U)+2eS(b'U).
$$
The derivatives of the last two terms are bounded in weighted
norm by $C_e\|U\|_w$ by the resolvent identity. The main pairing
in the equation for $2U_t$ is
$$
 -\int w A U_y^2+\int\left((w'A)'/2+w'b-wb'\right) U^2 .
$$
Near zero the potential divided by $w$ equals
$$
 \frac{\sigma(t,0)^2/8-b(t,0)/2}{y}+O(1).
$$
This yields a strictly negative multiple of $1/y$ by (1).
Together with the correlation gap the surviving dissipation is
a fixed positive multiple of
$$
 \|D\|_w^2+\|sU_y\|_w^2+\|1_{y<y_*}U/\sqrt y\|_w^2 .
$$

For rigor first restrict to compact price sets and use a squared
factor cutoff vanishing below $\delta$ and equal to one above
$2\delta$, with a second cutoff at infinity. On interior regions
$U_y$ is initially a measure. The secondary mollification proof
of Section 4 of the one-sided note applies there with constants
allowed to depend on the cutoffs: $s$ is Lipschitz there and the
already estimated convolution remainders have locally square
integrable derivatives where needed. For the mixed term written
as $m_0D_y$, use $\partial_y(m_0D)-m_0'D$ on these interiors.
First remove the secondary mollifier. Only $s U_y$ is needed
in the resulting interior identity, equivalently its dissipative
inequality by lower semicontinuity. Integrate the cutoff cross
terms by parts before taking the boundary limit. Since $A=O(y)$,
$|s|=O(\sqrt y)$ and $|w'|\le Cw/y$ near zero, the errors
from derivatives of the lower cutoff cost small multiples of
the retained squares plus
$$
 C_e\int_\delta^{2\delta}w U^2/y\,dy .
$$
For example the mixed leading derivative of the cutoff costs
$C|\chi\chi'| w\sqrt y |DU|$ for the unsquared cutoff $\chi$.
For the rank term use the same Young bound with $J S\nu$,
charging the already included $C e^{-3/2}|J|^2$ cost.
Diffusion and drift cutoff potentials cost at most $Cw/y$.
For almost every date $|U(t,x,y)|\le
2e^{-1}\Pr(Y_t\le y)$ by the common factor marginal.
Hence the last boundary integral integrated in time is at most
$C_e\delta^{p-1/2}$ by (2), locally uniformly in price.
The large cutoff errors vanish by bounded coefficients, square
integrability of $U,D$ and absorption against the weighted
gradient. This justifies the retained squares by exhaustion.
No zero boundary condition on a classical density is presumed.

## 5. Closing the threshold energy

The analogue of the base estimate now has right side
$K e^{-3/2}\|J_0\|^2+C_e\|U\|_w^2$, with spatial integration
understood. For the threshold test $\Psi$ subtract the CDF at
$c_\infty$ as in the cumulative proof. Exponential convergence
gives operator norm $O(\sqrt{1+|\log e|})$ by splitting the
factor line where the exponential envelope is of size $e$.
Consequently the tested price error is
$O(e\sqrt{1+|\log e|})\|D\|_w$: apply the rank replacement
after testing, and use the same exponential split for the
truncated noise moment as in [two ends](TWO_END_MULTIPLIER_ENERGY.md).
The tested factor flux needs only $A U_y$, controlled by $sU_y$.
These distributional tests can be made on the full line using
extensions of the threshold functions across zero. There is no
boundary mass in $U_y=(P-U)/e$ for almost every date by (2).

Multiply the threshold energy by $L e^{-3/2}$ with $L$ large
fixed before taking $e$ small. The squared threshold error now
costs $O(L e^{1/2}(1+|\log e|))\|D\|_w^2$, which is absorbable.
All lower-order constants can depend on the selected $e,L$.
The scalar weight in the finite-moment version is independent
of $y$, so the same argument works on compact price cutoffs
before its Osgood estimate. The outward tail and initial trace
use the weighted measure bound of Section 3, with no moment of
the initial factor required. For the linear dominated-cylinder
restart the rank term is absent. The boundary calculation still
applies by domination by the original factor marginals, and
translations of the one-sided kernel on the nonnegative line
are continuous into $L^2(w)$ by dominated convergence locally
and exponential decay at infinity. This gives equality of
one-date laws and then of continuous path laws as in the parent
proofs.

## 6. A nonnegative mean-reverting example

For $dY=\kappa(\theta-Y)dt+\xi\sqrt Y\,dB$ with positive
constants, use $z=\log(1+Y)$. The transformed coefficients are
$$
 b(z)=\kappa((1+\theta)e^{-z}-1)
 -\tfrac12\xi^2 e^{-z}(1-e^{-z}),\qquad
 s(z)=\xi\sqrt{e^{-z}(1-e^{-z})}.
$$
They meet the above conditions for $2\kappa\theta/\xi^2>1/2$.
For instance $V=c(t,x)+a_1(t,x)/(1+Y)$ becomes
$c(t,x)+a_1(t,x)e^{-z}$, subject to the stated regularity,
positivity and contrast or moment assumptions. The coordinate
map is invertible. This does **not** cover $V=Y$, which both
vanishes and is unbounded. The general existence hypotheses and
Lean verification remain open.
