# A last-interval comparison for strong traces under the full price target

## Statement

Use [common tangent charts](COMMON_TANGENT_CHART.md), including
its local two-sided mean bounds and moving chart condition (1).
Do not assume initial limits of the target, factor volatility or
correlation. Do not assume bounded variation of the mean.
For the multiplier alone require on each compact spatial set $K$
$$
 \lim_{h\downarrow0}\limsup_{T\downarrow0}
 \frac1h\int_{1-h}^1
 \|V(Ts,\cdot)-V(T,\cdot)\|_{L^\infty(K)}\,ds=0 . \tag{1}
$$
Use admissible dates throughout. This holds for autonomous
multipliers, locally uniform initial limits, or uniform continuity
in logarithmic time on each compact, which allows oscillation.

Then for the two laws, with conditional factor sections $P_i$,
on every compact price interval $J$ and $1\le p<\infty$,
$$
 \|m_1(T,\cdot)-m_2(T,\cdot)\|_{L^p(J)}\longrightarrow0,\qquad
 \int_J P_i[|V(T,x,\cdot)-m_i(T,x)|]\,dx\longrightarrow0 .
 \tag{2}
$$
No unique time tangent is claimed. In particular (2) compares
two laws at the same dates. It need not give a time-independent
limit for either law.

## 1. Scalar cost and its spatial slope

Along any sequence $T\downarrow0$ extract the common limiting
chart $Z$ and the time tangents $\bar a,\bar C$ of the linked
proof. By spatial compactness extract also $V(T,\cdot)\to V_*$
locally uniformly. The horizontal entry in physical coordinates
satisfies, for every fixed $(x,y)$,
$$
 \int_{1-h}^1\bar C_{11}(s,x,y)\,ds
 = V_*(x,y)\int_{1-h}^1\bar a(s,x)\,ds+o(h). \tag{3}
$$
Indeed the unaveraged entry is $a(Ts,x)V(Ts,x,y)$.
First pass to the extracted limit for fixed $h$ and then use
(1) and boundedness of $a$. The formula uses no time derivative.

Denote by $I(x)$ the least scalar action at time one, starting
from $x_0$, with variance $\bar a$. This is also the least joint
action to reach horizontal coordinate $Z(x)$, with the factor
endpoint free. The same equality of endpoint costs holds at
every earlier horizon, by the reachable interval argument in
common tangent charts. For the joint interval, interpolation
between the zero control and an extreme control fills all
intermediate prices by continuous dependence.

The scalar rightmost endpoint as a function of control budget
$R=\|h\|_2$ is locally bi-Lipschitz. On bounded budget ranges,
scaling an optimizing control down changes its terminal price
by at most $C|\Delta R|$ by Grönwall. Adding the constant
$\Delta R>0$ to an optimizer stays within the increased budget.
The trajectory difference solves a scalar linear equation with
coefficient bounded in absolute value by $C|h(s)|$ and forcing
at least $\sqrt{a_{\min}}\Delta R$. Its terminal value is at
least $c\Delta R$. The same reasoning with opposite sign holds
on the left. Since $I=R^2/2$ at the extreme price, $I$ is
locally Lipschitz and $p=I'(x)$ exists and is nonzero almost
everywhere off $x_0$. Fix such a price where also
$z'=Z'(x)>0$ exists, as holds almost everywhere by the chart
bounds.

## 2. Splicing only the last interval

Take any minimizing joint path $\zeta=(z,y)$ ending at
$(Z(x),y_*)$. Write $x_h=Z^{-1}(z(1-h))$, $E_h$ for the
joint action spent on the last $h$ units of time and
$A_h=\int_{1-h}^1\bar a(s,x)\,ds$.
By equality of the earlier reachable intervals there is a
scalar path to $x_h$ at time $1-h$ costing at most $I(x)-E_h$.
Append to it the deterministic scalar velocity $p\bar a(s,x)$.
Its new endpoint is $x_h+pA_h$. By spatial Lipschitz continuity
and ellipticity the appended cost is
$\tfrac12 p^2 A_h+O(h(|x_h-x|+h))$. Hence
$$
 I(x_h+pA_h)\le I(x)-E_h+\tfrac12p^2 A_h+
                       O(h(|x_h-x|+h)). \tag{4}
$$
On the compact path $|x_h-x|\le C\sqrt{h E_h}$ by the control
representation and the inverse chart bound. Local Lipschitz
continuity in (4) first gives
$E_h\le C(h+\sqrt{hE_h})$, so $E_h=O(h)$ and
$|x_h-x|=O(h)$. Expanding (4) at the **fixed terminal price**
now yields
$$
 p(x-x_h)\ge E_h+\tfrac12p^2 A_h+o(h). \tag{5}
$$
No differentiability of the cost with respect to the horizon
or of any earlier value function is used.

By differentiability of $Z$ at $x$, the left side equals
$(p/z')(z(1)-z(1-h))+o(h)$. Apply the quadratic Young inequality
to the joint control on that interval. With
$X_s=Z^{-1}(z(s))$ this gives
$$
 p(x-x_h)\le E_h+\frac{p^2}{2(z')^2}
     \int_{1-h}^1\bar C_{11}(s,X_s,y(s))\,ds+o(h).
$$
All last-interval spatial displacements are $O(h)$ by the same
energy estimate. Thus we can replace the spatial arguments by
$(x,y_*)$ with error $O(h^2)$ and apply (3). Comparing with
(5), cancelling $E_h$ and using $A_h\ge a_{\min}h$ gives
$$
 \boxed{V_*(x,y_*)\ge Z'(x)^2.} \tag{6}
$$
This is deliberately one-sided. Equality for every optimizing
factor endpoint is not required.

## 3. Converting the one-sided gap to strong convergence

Put $m_*(x)=Z'(x)^2$ almost everywhere. At a price as in section
2, the joint terminal event in a sufficiently small neighborhood
of $x$ with $V(T,X_T,Y_T)\le m_*(x)-\epsilon$ has upper exponent
strictly below $-I(x)$ along the extraction. Otherwise compactness
of bounded action paths and local convergence to $V_*$ would
give a minimizing endpoint violating (6). More explicitly one
may first remove large rectangles at cost greater than $I(x)+1$,
use half the separation for the limiting closed constraint, and
apply the compact path upper bound of common tangent charts.
Shrinking the price neighborhood gives the strict gap by compactness.

For any $\delta>0$ the scalar density on a sufficiently small
interval about $x$ is at least $\exp(-(I(x)+\delta)/T)$ almost
everywhere for small extracted $T$. To see this take a scalar
minimizer and stop it at time $1-\theta$, at price $x_\theta$.
The lower bound of the linked proof gives the cost at most
$I(x)$ for any fixed neighborhood of $x_\theta$ at that time.
Since $|x-x_\theta|^2/\theta$ tends to zero by absolute continuity
of the energy integral, the Gaussian transition lower bound
under (H) on the last $\theta T$ costs less than $\delta/2$
in exponent by first choosing $\theta$ small and then both
neighborhoods small. This uses only the scalar Markov diffusion
to evaluate the calibrated density.

Divide the terminal probability estimate by this density lower
bound, with $\delta$ smaller than the gap. It gives an exponentially
small Lebesgue integral of the conditional probability of a
downward deviation on that neighborhood. The disjoint Vitali
selection of [strong conditional traces](STRONG_CONDITIONAL_TRACE.md)
uses only this downward bound and positivity. At Lebesgue points
of $m_*$ shrink the neighborhoods until the mean oscillation
relative to $m_*(x)$ is below $\epsilon$. Retain finitely many
disjoint such intervals leaving arbitrarily small measure on
the given compact. It follows that
$\int_J P_i[(m_*-V)_+]\,dx\to0$.
Jensen gives the corresponding negative-part convergence of
$m_i-m_*$. The square roots converge weak-star to $Z'$ by
differentiation of the extracted primitives. Their negative parts
therefore force strong $L^1$ convergence of the square roots,
and local bounds give strong convergence of $m_i$ in all finite
powers. Finally
$P_i|V-m_*|=m_i-m_*+2P_i[(m_*-V)_+]$.
Both laws have the same extracted profile, so (2) follows by
subsequence contradiction.

The extra chart and mean hypotheses remain. This is a strong
small-time comparison, not equality at positive dates, and does
not prove uniqueness under (H), (L), (C). The argument is
analytical without Lean verification.

[Averaged conditional factor comparison](AVERAGED_FACTOR_COMPARISON.md) uses both time directions at regular horizons and allows arbitrarily oscillating monotone multipliers.
