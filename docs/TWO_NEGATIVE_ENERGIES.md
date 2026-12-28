# Two negative Sobolev energies without small multiplier oscillation

## Statement

Use the model of [negative Sobolev comparison](NEGATIVE_SOBOLEV_COMPARISON.md):
full (H), bounded Borel factor drift, unit factor diffusion, independent
drivers, deterministic start $(x_0,y_0)$ and bounded uniformly positive
$V(t,x,y)$. Require $V$ uniformly Lipschitz in $y$, with no smallness
of the Lipschitz constant or contrast. Keep the positive-strip reference
regularity of that note. Replace its entire small-time assumption by
the following bounds on the reference conditional density $R$ only,
where $z=y-y_0$ and norms here are in $y$:
$$
 \operatorname{ess\,sup}_x\|R(t,x,\cdot)\|_2\le C t^{-1/4},
 \qquad
 \operatorname{ess\,sup}_x\|zR(t,x,\cdot)\|_2=o(1).
 \tag{1}
$$
Then every calibrated weak competitor has the same joint laws at
all dates. Fixed-reference uniqueness in law from the initial point
again suffices for trajectory uniqueness. This allows bounded
autonomous nonconstant multipliers at the level of the coefficient
assumptions. Condition (1) is a real additional restriction in the
price wings and has not been shown for such multipliers in general.

## 1. Gain of square integrability by factor smoothing alone

Write $d=p-r$, $r=qR$, $A=A_p=aV/m$, $A_r=aV/n$ and
$L=A d+H$ with $H=(A-A_r)r$. Before knowing a competitor density,
use its conditional probability $P$ and $m=P(V)$, $n=R(V)$.
By Lipschitz continuity,
$|m-n|^2\le C(P+R)(z^2)$. The bounded drift and Brownian factor
give $\int q(P+R)(z^2)\le Ct$. Hence, using $\|q\|_\infty\le C/\sqrt t$
and (1), the following full spatial bounds hold near zero:
$$
 \|H\|_2^2\le C,\qquad \|zH\|_2^2\le C\sqrt t,\qquad
 \|r\|_2\le C t^{-1/2}.
 \tag{2}
$$
All three norms are bounded away from zero time by the strip hypotheses.

Convolve (1) of the linked proof only in $y$ with a nonnegative
smooth kernel of radius $\epsilon$ and mass one. For each fixed
$\epsilon$ the convolved measures $p^\epsilon,r^\epsilon$ have
space-time $L^2$ densities since their spatial norms are at most
$C\epsilon^{-1/2}\|q_t\|_2$. The same holds for bounded coefficient
multiples convolved after multiplication. In particular the energy
chain rule there applies, with zero initial trace by distributional
continuity. Crucially $A$ is uniformly Lipschitz in $y$ even if
$m$ is only measurable in price. Thus
$$
 L^\epsilon=A d^\epsilon+H^\epsilon+e_\epsilon,\qquad
 \|e_\epsilon(t)\|_2\le C\sqrt\epsilon\,\|q_t\|_2 .
$$
No regularity of $m$ in $x$ is needed.

For clarity set $G=(1-K\partial_{xx}-\partial_{yy})^{-1}$ with
$K$ the midpoint of the uniform positive bounds on $A$ and put
$E(v)=\langle v,Gv\rangle$. In the energy identity for
$v=d^\epsilon$, the gap $K-\|A-K\|_\infty>0$ absorbs the
principal error, leaving costs $C(\|H\|_2^2+\|e_\epsilon\|_2^2)$
and $CE(v)$ from the price terms. For $f=(bd)^\epsilon$,
$\|f\|_1\le C$ and
$\|f\|_2\le C(\|v\|_2+2\|r\|_2)$ by positivity. Interpolation
and the two-dimensional Sobolev estimate yield
$$
 |\langle f,\partial_y Gv\rangle|
 \le C(\|v\|_2+\|r\|_2)^{1/2}E(v)^{1/4}\|v\|_2^{1/2}
 \le \delta\|v\|_2^2+C_\delta(1+E(v)+\|r\|_2).
$$
The last cost is integrable. Grönwall and weak compactness give
$d\in L^2(dt\,dx\,dy)$, initially and on the whole horizon.
Now repeat the energy estimate **without smoothing**. The drift
cost uses $\|bd\|_2\le C\|d\|_2$, so (2) gives the sharper bound
$$
 E(d(s))+\int_0^s\|d\|_2^2\,dt\le Cs . \tag{3}
$$

## 2. A second energy starting at the same atom

For $v_1=zd$ the price flux is $U_1=zL=A v_1+zH$.
Multiplication of the difference equation by $z$ adds exactly
$-2\partial_y d+2bd$ to the equation for $2\partial_t v_1$,
in addition to $\partial_{xx}U_1+\partial_x U_1+
\partial_{yy}v_1-2\partial_y(bv_1)$.
To justify integrability first use a smooth truncation
$z_N=z\chi(z/N)$ with $\chi$ compactly supported and one near zero,
$0\le\chi\le1$, $N\ge1$. The extra terms are
$-2\partial_y(z_N'd)+z_N''d+2z_N'bd$ with uniformly bounded
coefficients. The same energy estimate for $z_Nd$ costs at most
$C(\|d\|_2^2+\|zH\|_2^2)$ besides its own energy. By (2),(3)
and Fatou, $zd$ is space-time square integrable. Its exact equation
then gives the continuous negative Sobolev trace, zero by the
common start and factor moments, and
$$
 E(zd(s))+\int_0^s\|zd\|_2^2\,dt\le Cs . \tag{4}
$$
The bound also gives square integrability over the whole horizon
by the strip assumptions.

## 3. Restoring coercivity at small time

Fix $1/4<\alpha<1/2$. Use the pair
$v=(d,t^{-\alpha}zd)$ and $U=(L,t^{-\alpha}zL)$.
By (3),(4) and dyadic summation $v$ is space-time square
integrable and its summed energy tends to zero at the atom.
For a.e. section $\int d\,dy=0$. Consequently
$$
 \left|\int Vd\,dy\right|
 \le C\left(\int_{\mathbb R}
 \frac{\min(z^2,1)}{1+t^{-2\alpha}z^2}\,dz\right)^{1/2}
 \|v\|_{L^2_y}\le C t^\alpha\|v\|_{L^2_y}.
$$
The last integral is bounded by $t^{2\alpha}$ times the integral
of $\min(1,z^{-2})$. The exact flux formula of the linked proof
now yields
$$
 \|U-Av\|_2\le
 C\left(t^{\alpha-1/4}+\operatorname{ess\,sup}_x\|zR\|_2\right)
 \|v\|_2=o(1)\|v\|_2 .
$$
Thus the same midpoint $K$ leaves a strictly positive energy gap
near zero for this pair, independently of contrast.

Sum the two energy identities on a positive subinterval. Writing
$\mathcal E$ for the sum, differentiation of the time multiplier
adds $-2\alpha E(t^{-\alpha}zd)/t$, which is nonpositive.
The two extra terms of section 2 now cost at most
$C t^{-\alpha}\|d\|_2\sqrt{\mathcal E}$. Young's inequality gives
$$
 \mathcal E'+c\|v\|_2^2\le C(1+t^{-2\alpha})\mathcal E .
$$
The coefficient is integrable. The lower endpoint energy tends to
zero by (3),(4) since $1-2\alpha>0$. Grönwall proves equality
on an initial interval.

On the rest of the horizon $d,zd\in L^2$ give exactly the weighted
integrability for the regularized reference weight of section 4
of the linked proof. Its coercivity argument gives equality at
all dates, then the common fixed-coefficient dynamics identify
trajectory laws under the stated uniqueness assumption.

This is an analytical proof without Lean verification. It does
not derive (1), remove the strip assumptions, or treat general
correlated and degenerate factors.

[Moving centers and correlated noise](CORRELATED_MOVING_CENTER.md) extend the initial comparison to any strict correlation gap and give a sufficient global criterion.
