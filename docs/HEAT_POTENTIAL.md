# A heat potential criterion at the level of integrated dissipation

This is an alternative to the [cubic criterion](CRITICAL_PROXY.md).
It keeps the bounded uniformly elliptic coefficient assumptions,
the point initial price and the uniform conditional second-moment tail
condition on the nonlinear region. It permits an integrable loss with
a small local heat potential instead of requiring its $3/2$ power to
be integrable. The two analytic conditions are not asserted equivalent.

[HeatPotential.lean](../LSV/Calibration/Comparison/HeatPotential.lean)
checks the expanded chain rule, scalar absorption, the integrated
potential estimate given the test balance and the zero-energy step.
The weak tests, approximation and application here are analytical.

## Hypothesis and conclusion

For $h\ge0$ on time and price extend by zero outside the strip and put

$$
k_h(r)=\operatorname*{ess\,sup}_{t,x}
\int_0^r\int_{\mathbb R}
\frac{e^{-|x-z|^2/(4s)}}{\sqrt{4\pi s}}\,h(t+s,z)\,dz\,ds .
$$

Use the extensions of conditional averages in the cubic criterion
with $m_t=\partial_x B+C$. Instead of the cubic exponents, assume
$m_x,B\in L^2$, $C\in L^1$ and
$k_{|m_x|^2+|B|^2+|C|}(r)\to0$ as $r\downarrow0$ for each required
test. Only a finite collection is used after the smoothing scale and
error tolerance have been fixed. With the other hypotheses unchanged,
all calibrated weak competitors agree in path law.

In particular in the compact rectangle setting of the last section of
the cubic note it suffices to have the local conditional price Fisher
information $I$ and $|q_x|^2$ integrable with this small-potential
property on the rectangle. Indeed the same quotient rules give the
pointwise majorant $C_0(1+I+|q_x|^2)$ there after smooth cutoff.
This still assumes bounded $V_x$ there, positive lower and finite upper
bounds on $q$ and the other hypotheses of that setting. The argument
does not infer potential smallness from mere finiteness of entropy
dissipation.

## A test against the backward heat equation

Let $I=[a,b]$ and let $V$ now denote a real energy field on time, price
and factor (not the model multiplier). Suppose $V(a)=0$,
$V\in L^2(I;H^1(\mathbb R^2))$ and
$2V_t=\partial_x J+\partial_y L+S$ with square-integrable fluxes and
source. Use the continuous $L^2$ trace. Then

$$
\int_I\!\!\int h V^2
\le 6 k_h(b-a)\int_I\!\!\int
(V^2+V_x^2+V_y^2+J^2+L^2+S^2).
$$

To prove this first smooth $h$ with a nonnegative compact space-time
approximate identity. The quantity $k_h(r)$ cannot increase, since
translations commute with the heat convolution over the fixed time
window. For the smooth source let $p$ solve
$-p_t-p_{xx}=h$, $p(b)=0$, by backward heat integration. Then
$0\le p\le d$ for any $d>k_h(b-a)$. Put
$\psi=2dp-p^2/2$. Consequently $0\le\psi\le2d^2$,
$d\le\psi'(p)\le2d$, and

$$
-\partial_t\psi-\partial_{xx}\psi=(2d-p)h+p_x^2 .
$$

Integration against $V^2$ and the weak equation give

$$
\int ((2d-p)h+p_x^2)V^2
=\int\psi(-V_x J-V_y L+VS)
+\int(2d-p)p_x V(2V_x-J).
$$

Both endpoint terms vanish. The test is justified by the Hilbert
triple identity with a bounded smooth multiplier, using spatial
cutoffs and square integrability. Bound the last integrand from above by
$p_x^2V^2+d^2(2V_x-J)^2$. The new square cancels and
$(2V_x-J)^2\le5(V_x^2+J^2)$. The first integral costs at most $d^2$
times the full energy on the right of the claim. Divide by $d$,
then apply Fatou along a convergent smoothing sequence and decrease
$d$ to the potential bound. There is no assumption on a derivative of
the original loss $h$.

## Applying the test to the rough reference metric

The finite mixture construction in the cubic note works with the
weaker integrability. Strong convergence of $L^2$ functions gives
strong $L^1$ convergence of their pairwise products. The chain rule
for compositions remains valid by smoothing on interior strips and
bounded convergence against the resulting integrable products.
The reciprocal weight therefore has

$$
w\asymp W=1+y^2,\quad |w_y|\le Cw,\quad
|w_x|+|B_w|\le \sqrt h\,W,\quad
w_t=\partial_x B_w+C_w,\quad |C_w|\le h W ,
$$

where $h$ is a fixed finite constant times a finite sum of the
hypothesis losses. Thus $k_h(r)\to0$. In particular the constants are
fixed before the time partition is chosen.

Use the exponentially conjugated price primitive $v$ and fluxes of
the cubic note. To see the required test field explicitly, write
$2v_t=\partial_x J_l+(\lambda+1)J_l+\partial_y F$ where

$$
F=d v_y-R(d_x v_y)+R L_f+2Z_l .
$$

For $V=\sqrt W v$ the three test coefficients are
$J=\sqrt W J_l$, $L=\sqrt W F$ and
$S=(\lambda+1)J-(\sqrt W)' F$. The squared norms of $V$ and its first
derivatives and of these three fields have time integral at most
$C_1\mathcal E_I$ on intervals of length at most one by the preliminary
bounds and $v_x=f-\lambda v$. Here $\mathcal E_I$ is the supremum of
$\|v\|_W^2$ plus the integrated principal dissipations of the cubic
note. It is finite before the test. On a zero-start slab this proves

$$
\int_I\!\!\int h W v^2\le 6 C_1 k_h(b-a)\mathcal E_I .
$$

One must still justify the moving-weight identity at the reduced
integrability. Convolve $w$ in time and price on interior strips,
denoting convolution by a subscript $n$. The derivative terms obey
the same bounds with $h_n$ in place of $h$ by Jensen. In particular
$k_{h_n}(r)\le k_h(r)$, so the preceding test gives the same uniform
bound for $\int h_n W v^2$ over the whole zero-start slab. The smoothed
identity can first be applied on interior subintervals with factor
cutoffs, as in the cubic note. Keep the weight derivative terms on the
error side and estimate their absolute values before passing to the
limit. They cost at most an arbitrarily small fixed fraction of the
principal dissipations plus $C\int(1+h_n)Wv^2$. No convergence of
these derivative products is required. All other terms converge by
dominated convergence using comparability with $W$ and the uniform
factor slope bound. In particular use the original unsmoothed flux
coercivity **after** this limit. Endpoints converge at almost all
dates. Send the left endpoint down to the zero trace, retain the
bounds on the full slab for all errors and take the essential supremum
in the right endpoint. This gives

$$
\mathcal E_I\le C_2\bigl(|I|+6 C_1 k_h(|I|)\bigr)\mathcal E_I .
$$

The constants are independent of the slab. A finite partition into
sufficiently short intervals gives zero difference by induction. The
continuous trace of the primitive permits each restart. The fixed
denominator cylinder argument in the cubic note then identifies paths.

## Size and limitation of the condition

A spatial loss $h(t,x)=1_{|x|<1}|x|^{-3/4}$ on a finite strip is
integrable but not in $L^{3/2}$. Its potential is bounded by
$\|h(t,\cdot)\|_1\sqrt{r/\pi}$ uniformly. The same bound applies to
any loss bounded in $L^\infty_t L^1_x$. An $L^1_t L^\infty_x$ loss
has small potential by absolute continuity of the time integral.

In contrast mere $L^1$ integrability does not suffice. For
$h(t,x)=t^{-1}1_{0<t<1}1_{|x|<\sqrt t}$, the space-time integral
is finite. At positive starting times $t$ arbitrarily close to zero,
with $|x|\le\sqrt t/2$, the heat mass of the later support at lag
$s\ge t$ is bounded below by an absolute positive constant by scaling.
The potential therefore dominates a constant times $\log(r/t)$
for $0<t<r<1/2$. This is an obstruction for an unrestricted loss,
not an example of nonuniqueness for calibrated solutions.
