# Strong tangent profiles and crossing factor levels

Use the hypotheses of [ordered multiplier comparison](ORDERED_MULTIPLIER_TRACE.md)
except for ordering. Fix a common tangent extraction, a compact price
interval $J$ and $0<\delta<1$. Write $d(x)=Z'(x)^2$,
$A=\bar C_{11}$ and $D=\bar a d$ as there. For each integer $M>0$
put $K=[-M,M]$. After further diagonal extraction let $\nu_s$ be the
time Young measure of the spatial functions $v_s^T=V(Ts,\cdot,\cdot)$
on $J\times K$. Dependence on the box is suppressed.

Assume that for almost every $(s,x)$, for $\nu_s$-almost every $v$,
$v(x,\cdot)$ is constant on
$$
 F(s,x)=\{y\in K:A(s,x,y)=D(s,x)\}. \tag{1}
$$
This is vacuous for empty sets and automatic for singleton levels.
Then for each law and all finite $p\ge1$,
$$
 \int_\delta^1\int_J P_i(Ts,x)
 [|V(Ts,x,\cdot)-d(x)|^p]\,dx\,ds\to0. \tag{2}
$$
In particular each mean converges strongly to the tangent profile.
The profile may depend on the extraction. If (1) holds on every
extraction, comparison of the two means holds along the full family.

## Why this includes ordered profiles

Include the target functions $a(Ts,\cdot)$ in the extraction, with
phase denoted by $b$. The possible phase pairs lie in a compact metric
space by uniform spatial Lipschitz bounds and Arzelà-Ascoli.
For completeness, take weak-star limits in time on a countable dense
rational vector space of continuous observables containing constants.
Outside one null set these are positive normalized bounded functionals,
hence extend to probabilities by Riesz representation. Density of simple
functions gives convergence against every integrable time-dependent
continuous observable in the Bochner sense. Spatial continuity gives
$A(s,x,y)=\int b(x)v(x,y)\,d\nu_s$ simultaneously on the box, using
the joint phase law here.

Under ordering, at fixed regular price all phases have the same weak
ordering for rational factor pairs almost surely for a.e. horizon.
Indeed test the negative part of each signed difference, which has
zero time integral. Fubini gives the assertion for almost every
$(s,x)$, and continuity extends the no-reversal property to real pairs
on the common full-measure set of phases (approximate a pair by rational
pairs and pass to a subsequence of signs). Equal effective values then
force equality almost surely since $b$ is strictly positive. A countable
dense subset of the compact level gives simultaneous equality on it.

## Proof of (2)

The effective dispersion estimate in section 1 of the linked note
uses no ordering. Thus at fixed $\epsilon>0$ the integrated conditional
mass in $K$ outside $F_\epsilon=\{|A-D|\le\epsilon\}\cap K$ vanishes.
The oscillation of $v(x,\cdot)$ on $F_\epsilon$ (zero on the empty
set) is measurable in $(s,x)$ and continuous in the phase, with
Lipschitz constant two in uniform norm. Measurability follows also
by using rational points of $K$ with tolerance $\epsilon+1/n$ and
taking the decreasing limit, by compactness. Integrate in $x$ and
apply the time Young measure convergence. As $\epsilon\downarrow0$
the limiting integral vanishes by (1) and bounded convergence.

Choose $f(s,x)$ the least point of $F$ when nonempty and zero
otherwise. This is measurable by testing minima of $|A-D|$ on
closed subintervals with rational endpoints. On the empty-level
set the integrated mass in $K$ tends to zero by effective dispersion,
first restricting to $\min_K |A-D|\ge1/n$, then letting $n$ increase.
Consequently
$$
 \int_\delta^1\int_J P_i(Ts,x)
 [1_K|V(Ts,x,\cdot)-V(Ts,x,f(s,x))|]\,dx\,ds\to0.
$$
Choose $M$ sufficiently large once and for all. The conditional Gaussian
tail estimate in [factor comparison](AVERAGED_FACTOR_COMPARISON.md)
makes the contribution outside this fixed box tend to zero:
the Gaussian exponent in $M^2/T$ dominates the scalar density cost
on $J$ and every fixed exponential square weight for small $T$.
Thus $m_i(Ts,x)-V(Ts,x,f(s,x))\to0$ in integrated absolute value.

Here is the extra compactness step. Put $u_T=\sqrt{m_i(Ts,x)}$.
The preceding estimate approximates $u_T$ in integrated absolute
value by $\sqrt{V(Ts,x,f(s,x))}$ using the square root inequality.
The integrated spatial translation modulus of this approximant on
the overlap of $J$ and $J-h$ is bounded by
$$
 C_M\left(|h|+\int_\delta^1\int_{J\cap(J-h)}
 |f(s,x+h)-f(s,x)|\,dx\,ds\right).
$$
It tends to zero uniformly in $T$ by translation continuity in
$L^1$. Thus replacing $u_T$ by its spatial cell averages on a
uniform partition of mesh $r$ costs $o_{r\to0}(1)$ in limiting
$L^1$, by integrating the translation bound over $|h|\le r$
and dividing by $r$.

On each fixed cell $[l,r']$ its integral converges uniformly in
essential horizon to $Z(r')-Z(l)$. Indeed the chart errors vanish
uniformly and the time displacement is bounded by
$|\log\delta|\sup_{\delta T\le t\le T}t\|Z_{i,t}\|_{\infty,J}$.
Hence the cell averages converge to those of $Z'$. Refining gives
$u_T\to Z'$ strongly in integrated absolute value. Local bounds
allow squaring. The approximation by the selected phase now proves
(2) for $p=1$, and the Gaussian tails and compact bounds give
all finite powers.

## Example of the extra scope

With constant target and
$V=3+\tanh y+\sin(1/t)\sin y$, the effective multiplier is
$3+\tanh y$ on every extraction (change variables to $1/s$ and
apply Riemann-Lebesgue). It is injective although instantaneous
order reverses for some pairs. This illustrates the level test only.
In fact (2) forces the selected effective endpoint to have $\sin y=0$
almost everywhere in this example, since the oscillatory absolute
sine has weak mean $2/\pi$ and the selected value converges to $d$.
The chart hypotheses therefore impose a genuine compatibility test.
No existence of such charts is asserted for the example.

This analytical argument assumes the charts, local mean bounds and
the level condition. It gives no positive-time identification or
path-law uniqueness and has not been checked in Lean.

[Fast branch oscillations](FAST_BRANCH_TRACE.md) treats a class where phase agreement fails.
