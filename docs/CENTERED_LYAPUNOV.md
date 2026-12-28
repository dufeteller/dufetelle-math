# Centering the Lyapunov entropy at the exact tilted score

## Conditional result

Work on positive time strips with the smooth densities and legitimate
integrations by parts of [Lyapunov entropy](LYAPUNOV_PAIR.md).
Assume also the mixed integrations below are justified, and the
conditional means are positive and differentiable in price. Use
the same initial price atom and common calibrated price marginal
$q$. The target retains (H). Assume a vanishing weighted entropy
trace along a sequence. We give sufficient moment and score tests
below for one-time uniqueness, without assuming the mismatch
bound of [factor primitive transfer](FACTOR_PRIMITIVE.md).

Write $p,r$ for the joint densities, $P=p/q$, $R_0=r/q$ for
the conditional densities and $Q_i$ for their variance tilts.
Let $m_i$ denote their means of $V$ and use the notation
$$
 h=\sqrt{m_1/m_2},\quad B=\partial_x\log(m_1/m_2),\quad
 X=\partial_x\log(p/r),\quad Y=\partial_y\log(p/r),\quad
 L=X-B=\partial_x\log(Q_1/Q_2).
$$
Here $X,Y$ are scores. Set $A_i=aV/m_i$, $c_i=\rho\eta\sqrt{A_i}$,
$A=A_1$, $c=c_1$, $d=\eta^2$, $g=1-\rho^2$. For the potential
$U$ of (L) use $W=1+\delta U$ with fixed $\delta>0$. Define
$$
 \mathcal D^2=P[W(AL^2+2cLY+dY^2)],\qquad
 S=R_0[(V/m_2)(\sqrt{P/R_0}-1)^2] .
$$
Thus $\mathcal D^2$ dominates both $P[WAgL^2]$ and
$P[WdgY^2]$ separately by completing squares. In particular
the factor estimate survives the centering of the price score.

## Exact production identity

Let $E_W$ be the weighted relative entropy and let $f=p/r$.
After subtracting $2\iint r\Psi(f)(\partial_t+\mathcal L_1)W$
from $2E_W'$, the remaining production is the integral against
$q\,dx$ of
$$
 -\mathcal D^2 - B P[WA L]
 +(h-1)P[W(J_x X+J_y Y)] . \tag{1}
$$
The subscripts on $J$ label components, not derivatives. They are
$$
 \begin{aligned}
 J_x={}&\frac{1+h}{h^2}\left(A_2+\frac{\partial_x(rA_2)}r\right)
 -\frac2h\frac{\partial_y(rc_2)}r-\frac4h c_2 W_y/W,\\
 J_y={}&\frac4h\frac{\partial_x(rc_2)}r .
 \end{aligned}
$$
In particular the remainder coefficients require no derivative
of the competing mean $m_1$. Derivatives of the reference flux
are still present and impose additional regularity.

To verify (1), put $\Delta A=A-A_2$, $\Delta c=c-c_2$.
The price mismatch after one integration by parts is
$P[WX(-\Delta A-\partial_x(r\Delta A)/r)]$.
Since $\Delta A=(h^{-2}-1)A_2$, its leading derivative term
is $ABX$ inside the weight. For the mixed mismatch
$2\int r\Delta c\,\partial_y(W f_x)$, take twice the expression
integrated in price minus the expression integrated in factor.
This yields, in the integrated production,
$$
 P\left[-4W\frac{\partial_x(r\Delta c)}r Y
 +4\Delta c W_y X+2W\frac{\partial_y(r\Delta c)}r X\right].
$$
Here $\Delta c=(h^{-1}-1)c_2$, so the leading derivative
term is $2cBY$ inside the weight. In particular the $W_y$
term cannot be omitted. The remaining algebra uses
$$
 -AX^2-2cXY-dY^2+ABX+2cBY
 =-AL^2-2cLY-dY^2-ABL .
$$
These operations concern integrals over the full state space.
They do not give a pointwise entropy balance at fixed price.

## Measurable sufficient tests

Write $H$ and $H_Q$ for the original and tilted Hellinger distances
in the convention of factor primitive transfer. Use
$\|s\|_{P+R_0}^2=(P+R_0)(s^2)$ and similarly for the tilts.
Suppose for some finite $M\ge1$ and measurable $K(t)\ge1$,
uniformly in price, that
$$
 \begin{aligned}
 C_0&=P[1/(WAg)]^{1/2}\le M,\\
 G_0&=P[A(W-1)^2/(Wg)]^{1/2}\le 1/(4M),\\
 \sqrt2\|\partial_x\log R_0\|_{P+R_0}&\le K,\qquad
 \sqrt2 a\|\partial_x\log Q_2\|_{Q_1+Q_2}\le K,\\
 P[WJ_x^2/(Ag)]^{1/2}+P[WJ_y^2/(dg)]^{1/2}
 +|P[WJ_x]|&\le K .
 \end{aligned}
$$
The small product condition is achievable by decreasing $\delta$
if $P[1/(Ag)]$ and $P[AU/g]$ are uniformly bounded, since
$(W-1)^2/W\le\delta U$. Uniform bounds of this type are extra.

Normalization of both pairs of conditional densities gives
$|P X|\le KH$ and $a|Q_1 L|\le KH_Q$ by subtracting the
reference score mean and applying Hellinger Cauchy-Schwarz.
Thus
$$
 |B|\le KH+M\mathcal D,\qquad
 |P[WA L]|\le KH_Q+G_0\mathcal D .
$$
The second bound uses $P[AL]=a Q_1 L$. For the remainder use
$X=L+B$ and $|h-1|\le\sqrt S$, $H_Q\le2\sqrt S$ to get
$$
 |(h-1)P[W(J_xX+J_yY)]|
 \le\sqrt S\,K[(1+M)\mathcal D+KH] .
$$
Consequently (1) is bounded above by
$$
 -\mathcal D^2/2+C_M K^2(H^2+S),\qquad C_M=100(1+M)^2 .
 \tag{2}
$$
Indeed the quadratic loss is at most $\mathcal D^2/4$ before
Young's inequality. The linear loss is bounded by
$K[H+(1+3M)\sqrt S]\mathcal D$, and the remaining loss by
$3K^2 H\sqrt S$. This bounds the production directly, even
when the separate squared mismatch estimate is unavailable.

## Two ways of closing the estimate

Use the primitive condition in factor primitive transfer with
allowance $a_0(t)$ and constant $b(t)$, so
$$
 S\le(2+a_0)H^2+(b^2/\delta)\mathcal D^2 .
$$
The following alternatives each suffice:

1. $K^2(3+a_0)$ is integrable and
   $C_M K^2 b^2/\delta\le1/4$.
2. The reference factor Poincaré inequality from that note
   holds with constant $C_P(t)$ and
   $C_M K^2[(3+a_0)C_P/2+b^2]/\delta\le1/4$.
   This alternative requires no integrability of $K^2$ at zero.

Indeed $W\ge\delta U$ and the Poincaré alternative gives
$H^2\le C_P\mathcal D^2/(2\delta)$. In either case absorb
the indicated part of (2). The potential term costs at most
$2C E_W$ by (L), and $\int q H^2\le E_W$. Grönwall from the
trace sequence gives $E_W=0$ at every positive date.
Identification of trajectory laws additionally uses uniqueness
of the common fixed-coefficient dynamics on each positive strip,
then continuity at zero.

The result is conditional. In particular a singular reference
price score can violate both tests in the wings. No implication
from (H), (L), (C) alone or verification for all six families
is asserted. These calculations are analytical, not Lean-certified.

[Marginal score cancellation](PRICE_SCORE_CANCEL.md) integrates the exact ratio derivative and handles a nonseparable scalar family under additional comparison hypotheses.
