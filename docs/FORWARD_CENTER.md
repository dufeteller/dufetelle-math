# Forward similarity from a price atom with dispersed factor law

[Weighted flux entropy](FORWARD_ENTROPY.md) gives automatic similarity in a bounded-level spatial energy class.

## Frozen problem and result

Use a standard Borel factor space, initial probability $\mu$ and
a fixed Borel multiplier $0<v(y)<\infty$ with
$$
 \int (v+v^{-1/2})\,d\mu<\infty .
$$
There is no uniform contrast bound. On $t>0,x\in\mathbb R$ consider
the frozen joint equation, in the clock with unit heat coefficient,
$$
 p_t=\partial_{xx}H,\qquad H=v p/M,\qquad
 M= \frac{\int v\,dp}{q},\qquad
 \int dp=\int dH=q(t,x)=\frac{e^{-x^2/(4t)}}{\sqrt{4\pi t}} .
$$
Here $p,H$ are positive factor measures per unit price, $0<M<\infty$
a.e., and the factor marginal is $\mu$. The equation is distributional
against bounded factor tests. The initial measure is $\delta_0\otimes\mu$.
There is exactly one forward similarity solution
$p(t,x)=t^{-1/2}P(x/\sqrt t)$, $H(t,x)=t^{-1/2}K(x/\sqrt t)$.
In fact it suffices to assume that **only the mean** $M$ depends
on $x/\sqrt t$. The conclusion is about joint one-time kernels
of this frozen equation. Neither similarity of all tangents nor
uniqueness for the full LSV equation is assumed or proved.

## The center law determines the profile

Write $z=x/\sqrt t$, $L=z^2/4$, $c_*=(4\pi)^{-1/2}$.
The profile equation integrates to
$$
 K'(z)=-zP(z)/2 .
$$
Indeed the integration constant vanishes by testing against normalized
expanding bumps, since $K$ and $zP$ are integrable in total variation.
Thus $K$ has a continuous version in variation, obtained by integrating
the right hand side as a kernel. The measure equalities can first be
tested on a countable generating algebra. On each ray $K$ decreases
in the positive measure order away from zero. Write $K(0)=c_* C$
for a probability $C$. Its null sets are $\mu$-null by monotonicity,
the equivalence of the two kernels and the factor marginal. Conversely
$\mu$-null sets have zero $K$ a.e., hence also at zero.

On bounded $z$ intervals the mean $M$ is bounded above a.e.
Indeed $\int dK/v=q(1,z)/M$, and a fixed band $v\le B$ carries
uniformly positive $K$ mass there by $K\le c_* C$ and the positive
minimum of $q(1,z)$. Hence the linear equation for $K$ integrates on
each band $1/n\le v\le n$, then by exhaustion, to
$$
 K(z,dy)=c_* e^{-r/v(y)}C(dy),\qquad P(z,dy)=M K(z,dy)/v(y),
 \qquad r=\int_0^z u M(u)/2\,du .
$$
The total mass determines $r$ on both rays. Define
$$
 F_C(r)=\int e^{-r/v}dC,\qquad L_C(r)=-\log F_C(r).
$$
Then $L_C(r)=L$. This continuous strictly increasing function of
$r$ ranges from zero to infinity. On $r>0$ its derivative is
$\int e^{-r/v}dC/v\,/F_C(r)>0$, so $M=1/L_C'(r)$.
Changing variables from $z$ to $r$ on both rays gives the exact
center equation
$$
 \mu(dy)=J_C(v(y))C(dy),\qquad
 J_C(v)=\frac1{\sqrt\pi\,v}
 \int_0^\infty \frac{e^{-r/v}}{\sqrt{L_C(r)}}\,dr .
$$
This integral is positive and finite for each fixed $v>0$:
$L_C$ is concave by Hölder, so $L_C(r)\ge L_C(1)\min(r,1)$.
Conversely any center law solving the equation yields the required
profile. The derivative identity holds across zero by continuity
of $K$ and integrability of $zP$. The initial weak trace follows
by dominated convergence in the integrated profile.

## The sign identity

Suppose $C_1,C_2$ solve the same center equation. Abbreviate
$J_i=J_{C_i}$, $F_i=F_{C_i}$, and $L_i=L_{C_i}$. Formally,
$$
 \int v(J_1-J_2)d(C_1-C_2)
 =\frac1{\sqrt\pi}\int_0^\infty
 (F_1-F_2)(L_1^{-1/2}-L_2^{-1/2})\,dr\ \ge0 .
$$
The sign follows because $s\mapsto(-\log s)^{-1/2}$ is increasing
on $(0,1)$. To justify the formula, **first truncate the $r$ integral**
to $[1/n,n]$. Tonelli applies separately to the four terms since
$v$ cancels. The sum of the two cross terms is at most the sum of
the diagonal terms, bounded by $2\int v\,d\mu$. Monotone convergence
therefore gives finite cross terms and the asserted identity.
But $C_i=\mu/J_i$, so the left hand side equals
$$
 -\int v\frac{(J_1-J_2)^2}{J_1J_2}\,d\mu\le0 .
$$
This forces $J_1=J_2$ almost everywhere under $\mu$ and $C_1=C_2$.
The argument compares full factor laws, including repeated levels.

## Existence without compact level support

For finite support, map each probability $C$ on the finite simplex
to the normalization of $\mu/J_C$. This is continuous, including
faces, by the bounds $r/v_{\max}\le L_C(r)\le r/v_{\min}$.
Brouwer gives a fixed point. Its normalization is one since
$\int J_C dC=1$ for every $C$, by the substitution $L=L_C(r)$
and the Gaussian integral. This proves existence on finite supports.

For general data approximate the level law by finitely supported laws
$\mu_n$ obtained by clipping $v$ to $[1/n,n]$ and rounding upward on
a geometric grid of ratio at most $1+1/n$. The random variables
$\sqrt{v_n}$ and $1/\sqrt{v_n}$ are dominated by an integrable
multiple of $1+\sqrt v+1/\sqrt v$. Let $C_n$ be center laws in level
space and put $A_n=\int dC_n/v$. Jensen gives $L_{C_n}(r)\le A_n r$,
hence
$$
 J_{C_n}(v)\ge 1/\sqrt{A_n v},\qquad
 A_n\le \sqrt{A_n}\int v^{-1/2}d\mu_n .
$$
Thus $A_n$ is bounded and $C_n\le C'\sqrt v\,\mu_n$ as measures.
This implies uniform tightness on $(0,\infty)$ by dominated convergence
of the approximating levels and their square roots.
Take a weak limit $C$ along a subsequence. For each $r>0$ one has
$F_{C_n}(r)\to F_C(r)$, and $L_{C_n}(1)$ is bounded away from zero.
Concavity now gives an integrable dominating function in the formula
for $J_{C_n}$ uniformly on each compact interval of positive levels.
The convergence of $J_{C_n}$ is locally uniform by the same estimate
applied to the supremum of the kernel on each compact interval.
Test the center equations against compact continuous functions to
obtain $\mu_{\rm level}=J_C C$. Lift to the original factor by
$dC_{\rm full}=d\mu/J_C(v)$, which has level law $C$. This completes
existence. Fatou also gives $\int dC/v<\infty$.

## Similarity of the scalar mean suffices

Suppose $M$ is similar but the joint law is not assumed similar.
Dilate the pair by $(p,H)\mapsto e^\tau(p,H)(e^{2\tau}t,e^\tau x)$
and average over $0\le\tau\le T$. All pairs have the same denominator,
price density and factor marginal. Hence the averages solve the same
linear relation and equation. Extract a limit as $T\to\infty$.
For precision one may realize the factor as a Borel subset of a Polish
space. On compact time intervals inside positive time both families
are tight in price by the Gaussian marginal. The first is tight in
the factor by $\mu$. For the flux, discard the region $1/M>K$
of small Gaussian space-time mass and bound the rest by $K v p$.
The factor marginal there is dominated after integration by a constant
times the finite measure $v\mu$. These bounds allow approximation of
bounded factor tests in $L^1(\mu+v\mu)$ after truncation. For the
linear relation truncate $1/M$ in the same way: on $1/M\le K$,
approximate bounded measurable price-time coefficients in $L^1(q)$
after truncating $v$, and then remove the level truncation by
$\int v\,d\mu<\infty$. The discarded region has flux mass at most
its Gaussian mass. Equivalently establish the relation on each
$1/M\le K$ and exhaust. Thus weak limits preserve both marginals
and $H=vp/M$. Translation of the averaging interval by a fixed
amount costs $O(1/T)$ on compact time intervals by the fixed price
marginals. The limit is similar, first for rational log translations
and then for all by distributional continuity. The center result
determines this limit and its mean.

It remains to identify the original unaveraged kernel. The common
mean now has the explicit profile above. Its reciprocal is bounded
by $\int dC/v$ since $L_C$ is concave. It is also bounded below on
compact subsets of positive time and finite price. Disintegrate over
$\mu$. For almost every factor value the two conditional price laws
solve the same scalar forward equation $u_t=(A u)_{xx}$ with
$A=v(y)/M(t,x)$ bounded and locally bounded below on positive time.
This follows by countable testing, with weakly continuous probability
versions: bounded $A$ gives continuity against smooth compact tests,
and cutoff tests give tightness on finite intervals from any one
ordinary time. Their initial trace is the price atom since the
integrated marginal tends to that atom and the scalar limits exist.

Here is a direct uniqueness justification for this last step.
For each scalar probability curve convolve in space by a positive
smooth compact approximate identity, writing $u_\epsilon$ and
$w_\epsilon=(Au)*\varphi_\epsilon$. With $R=(1-\partial_{xx})^{-1}$
the energy satisfies
$$
 \tfrac12\partial_t\langle u_\epsilon,Ru_\epsilon\rangle
 =\langle Ru_\epsilon,w_\epsilon\rangle-
   \langle u_\epsilon,w_\epsilon\rangle .
$$
The kernel of $R$ is bounded by $1/2$. Integrating gives a uniform
bound on the integral of the last nonnegative product. Local lower
bounds on $A$ therefore give local space-time $L^2$ densities away
from time zero. For the signed difference $d$ take its spatial cumulative $U$.
It is bounded by two and satisfies $U_t=(A d)_x$, by testing with
upper primitives and removing cutoffs using the finite masses.
On any compact strip inside positive time $U_x=d$ is square
integrable and $U_t$ is in the local dual first-order space.
Test with $\chi_R^2 U$ for a smooth cutoff equal to one on $[-R,R]$,
zero outside $[-2R,2R]$, with derivative bounded by $C/R$.
Young's inequality yields for $0<s<t$
$$
 \int \chi_R^2 U(t)^2+\int_s^t\!\!\int \chi_R^2 A d^2
 \le \int \chi_R^2 U(s)^2+C\|A\|_\infty(t-s)/R .
$$
For fixed $R$ the initial term tends to zero by the common atom
and bounded convergence of the cumulatives away from zero. Letting
$R$ grow proves equality. This identifies the original kernel without
assuming its similarity.

## Scope of verification

The center identity and reduction are analytic. Lean checks scalar
sign, moment and cutoff inequalities. This note does not prove that
the mean is similar in every forward tangent of an LSV solution,
or that matching tangents determine calibrated trajectory laws.
