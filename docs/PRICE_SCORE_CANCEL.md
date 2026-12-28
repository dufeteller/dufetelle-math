# Removing the marginal price score from the comparison cost

## Conditional theorem

Use the bounded, uniformly elliptic real-factor hypotheses of
[two growth estimates](TWO_GROWTH.md), including positive-strip
regularity, the reference joint exponential score condition and
matched finite initial levels. Delete smallness of the contrast.
Use log price, $q$ its common density, $P=p/q$, $R_0=r/q$ the
conditional densities and $E=\int p\log(p/r)$. Assume:

* With $F=1+\partial_x\log(aq)$, there is a constant $\lambda>0$
  and nonnegative locally integrable $b(t)$ such that
  $2q_t\ge q(\lambda F^2-b(t))$ on positive strips. The scalar
  equation is $2q_t=\partial_x(aq F)$. Assume the regularity to
  pair it with the ratio test below and pass to spatial cutoffs.
* The conditional reference scores satisfy
  $$
  1+\int(P+R_0)|\nabla_{x,y}\log R_0|^2\,dy\le K(t)^2
  $$
  uniformly in price. Assume bounded first spatial derivatives of
  the primitive coefficients, as in the signed calculation, and
  legitimate strip integrations including factor integration by
  parts. Require for some small fixed $t_*>0$
  $$
  \int_t^{t_*}(K^2+b)\,ds=o(1/t).
  $$
  Local integrability away from zero is understood.

Then the original one-time and trajectory laws coincide. In
particular $K^2+b=O(1/t)$ suffices with **no small constant**.
The scalar inequality is extra under (H). The conditional score
bound is a pair assumption, even though only the reference score
is differentiated. This is not a deduction under (H), (L), (C).

## Exact extraction of the price score

Use the notation of [centered Lyapunov entropy](CENTERED_LYAPUNOV.md)
with weight $W=1$, and put $z=h^2=m_1/m_2$,
$\Phi(z)=z-1-\log z$. Uniform multiplier bounds put $z$ in a
compact positive interval. Write $H$ for the conditional Hellinger
distance. Since $|m_1-m_2|\le C H$,
$$
 |h-1|+|z-1|\le C\sqrt{\Phi(z)}\le C' H .
$$
The mean ratio derivative is $B=\partial_x\log z$.
In the components of the remainder separate
$$
 J_x=(1+h)A F+J_x^0,\qquad J_y=4c F+J_y^0 .
$$
Indeed $A_2=aV/m_2$, $c_2=h c$, and
$\partial_x\log q-F=-1-a_x/a$. Thus the remaining components
only involve bounded coefficients, their spatial derivatives,
conditional reference scores and $\partial_x m_2$, the latter
bounded by $CK$ by differentiating $R_0(V)$. Consequently
$P[(J_x^0)^2+(J_y^0)^2]\le C K^2$. No division by the
correlation is used.

The terms carrying $F$ in twice the entropy derivative are
$$
 q F\left[a(z-1)B+a(z-1)Q_1 L+4(h-1)P[cY]\right],
$$
where $Q_1$ is the variance tilt, $L=X-B$ and $Y$ is the
factor derivative of the log density ratio. The first term
integrates exactly:
$$
 \int aq F(z-1)B\,dx
 =\int aq F\,\partial_x\Phi(z)\,dx
 =-2\int q_t\Phi(z)\,dx .
$$
Cutoff errors in this step vanish for finite marginal Fisher
integral by boundedness of $\Phi$ and Cauchy-Schwarz.

Two cancellations are needed for the rest. Normalization of the
tilted conditional densities gives
$Q_1 L=-(Q_1-Q_2)(\partial_x\log Q_2)$, hence
$|Q_1 L|\le CKH$ by Hellinger Cauchy-Schwarz and bounded tilt.
For the mixed term integrate in the factor at fixed price:
$$
 P[cY]=-(P-R_0)[c_y+c\,\partial_y\log R_0] .
$$
Indeed the reference expectation on the right vanishes by
integration by parts. The coefficient $c=\rho\eta\sqrt{aV/m_1}$
has bounded factor derivative since $m_1$ is constant in the
factor variable. Thus $|P[cY]|\le CKH$ even for arbitrary
strict correlation bound. The last two terms together cost
at most
$$
 q\,C |F|\sqrt{\Phi(z)}KH
 \le q\,\lambda F^2\Phi(z)/2+C_\lambda q K^2 H^2 .
$$
The scalar inequality absorbs the first cost. The remaining
price term is bounded by $C q b H^2$ after integration.

## Other terms and the initial atom

With $\mathcal D$ from centered Lyapunov entropy, bounded
ellipticity gives $P[L^2+Y^2]\le C\mathcal D^2$. Since
$PX=-(P-R_0)(\partial_x\log R_0)$,
$|B|\le C(\mathcal D+KH)$. In the residual term
$-B P[A L]=-a B Q_1L$ use the tilted normalization again.
Together with the $J^0$ terms the absolute cost is at most
$C KH\mathcal D+C K^2H^2$. Young's inequality absorbs half
the dissipation. We conclude
$$
 2E'+\tfrac12\int q\mathcal D^2+
 \tfrac{\lambda}{2}\int q F^2\Phi(z)
 \le C_\lambda(K^2+b) E .
$$
Here conditional squared Hellinger distance integrates to at
most $E$. The positive-strip inequality propagates any zero.
If $E$ is positive somewhere it is positive at all earlier
positive dates. The trace and quadratic estimate of two growth
estimates, which do not use small contrast, then give
$1+\log(1/E(t))\ge c/t$ near zero. Integrating the new inequality
backwards from a fixed small date bounds that same quantity by
a constant plus $C_\lambda\int_t^{t_*}(K^2+b)=o(1/t)$.
This contradiction proves equality at each date. Fixed-coefficient
uniqueness on positive strips and continuity at zero give equality
on trajectory space under the retained hypotheses.

## Scalar check

For $a=a(t)$ bounded positive and bounded away from zero,
measurable in time, let $u=\int_0^t a(s)\,ds$, $w=x-x_0$.
The Gaussian marginal has mean $x_0-u/2$ and variance $u$.
Hence
$$
 F=1/2-w/u,\qquad 2q_t/q=a(t)(w^2/u^2-1/u-1/4).
$$
Since $F^2\le2w^2/u^2+1/2$, the scalar test holds with
$\lambda=\inf a/2$ and $b=\sup a(1/u+1/2)$, using essential
bounds. This verifies only the scalar hypothesis. The exact
price-score identity itself does not require spatial constancy.
The proof is analytical and not Lean-certified.

## A nonseparable scalar family

On $0<t\le1$ let $a_1=1$, $a_2=1+t\,j(t)$ for a measurable
function $0\le j\le1$ (these subscripts label component targets
only in this example). Let $q_i$ be the two Gaussian marginals
just computed and set
$$
 q=(q_1+q_2)/2,\qquad
 a=(a_1 q_1+a_2 q_2)/(q_1+q_2).
$$
The scalar equation follows by linearity in $q$ and $aq$,
with the same initial atom. The target lies in $[1,2]$.
Writing $u_i=\int_0^t a_i$ and $D=1/u_1-1/u_2\ge0$,
the ratio $q_2/q_1$ is $c(t)\exp(Dw^2/2)$ with $c(t)$ bounded
above and below by positive constants. Thus
$|\partial_x a|\le C |a_2-a_1|D|w|\exp(-Dw^2/2)
\le C|a_2-a_1|\sqrt D$. This is uniformly bounded because
$u_2-u_1\le t^2/2$. When $D=0$ the derivative vanishes.
The bounded Lipschitz scalar coefficients identify the mixed
density by uniqueness of the scalar forward equation.
Taking $j=1$ gives a nonseparable example: the target tends
uniformly to one at zero, yet is spatially nonconstant at every
positive date.

Finally $F$ is the convex average of the component $F_i$ with
weights $a_i q_i/\sum_j a_j q_j$. Hence
$q F^2\le 2\sum_i q_i F_i^2/2$. Adding the two component
inequalities proves the scalar test with $\lambda=1/4$ and
$b=2(1/t+1/2)$. No joint conditional score estimate for this
family is implied.

[A weak spatial test](WEAK_PRICE_TEST.md) avoids the marginal time derivative bound and exhibits a target in (H) failing that bound.
