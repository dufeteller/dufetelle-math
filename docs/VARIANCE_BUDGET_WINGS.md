# A variance budget and subquadratic wing growth on fixed windows

Use the weak setting of [automatic window Fisher](AUTOMATIC_WINDOW_FISHER.md).
In addition assume bounded scaled derivatives of $V$ through one
in time and two in space including the mixed derivative. On each
outer box assume
$$
 B=B_0+e,\qquad |e|\le K,\qquad |B_0|+|\partial_l B_0|\le KR .
$$
This decomposition holds for [the scalar bridge class](SCALAR_BRIDGE_SCORE.md)
by taking the explicit leading score there and differentiating
only that leading term in space. No uniform derivative bound on
the remainder is needed.

Let $0<d\le1/8$, $\sqrt d\le w\le1$, and set
$$
 P=d^{-1}+R/w,\quad L_*=\log(e_{\rm Euler}+R^2+d^{-1}),\qquad
 \Omega=[1-d,1]\times[-4w,4w] .
$$
Write $\langle\cdot\rangle$ for averages on $\Omega$. Then
$$
 \langle B^2\operatorname{Var}_f(V)\rangle\le K P\sqrt{L_*},
 \qquad
 \langle I\rangle\le K(P L_*+R\sqrt P\,L_*^{5/4}). \tag{1}
$$
In particular on fixed windows the Fisher cost is at most
$K R^{3/2}\log^{5/4}(e_{\rm Euler}+R)$, improving the quadratic
power. The improvement need not hold at the intrinsic time scale.

## 1. A decomposition requiring no quantitative clock bound

Write $T=Vf/n$, $J=s_{\rm fac}\sqrt{aV/n}\,f$,
$D=T-f$, $C=q_u/q$. The [conditional equation](TRANSPORTED_RECTANGLE_ENTROPY.md)
is
$$
 2f_u=(aT_l)_l+(2aB_0+p)T_l+2CD+
 2\rho\partial_z(J_l+BJ)+\partial_z((s_{\rm fac}^2 f)_z-2bf)
$$
with $|p|\le K$. Since $2C=(a_l+aB)_l+B(a_l+aB)+k(a_l+aB)$,
$$
 2C=aB^2+E+\partial_l H_0,\qquad
 H_0=a_l+ae,\qquad |H_0|\le K,\quad |E|\le KR.
$$
One may integrate $\partial_l H_0$ by parts against the slice
pairings below: locally the derivative is a bounded function by
the classical marginal assumptions, but its bound need not be
uniform.

Use a cutoff $\psi=\eta\beta^2$ on the outer box
$[1-2d,1]\times[-8w,8w]$, equal to one on $\Omega$, vanishing
at the left time end and price edges, with derivative costs
$K/d,K/w,K/w^2$ in time, price and twice in price respectively.
Use a bar for averages on this outer box. The automatic estimate
with twice the time length and twice the price radius gives
$\overline I\le K(R^2+d^{-1})L_*$. Its proof works unchanged
for widths up to two (all score constants on the enlarged box
change by fixed factors only).

For $L=\log(f/\gamma)$ with the polynomial floor of that note,
$U=\int fL^2$, one also has $\overline U\le K L_*^2$.
Indeed the negative log part is bounded after factor integration,
the positive density log is bounded by $K+\log(1+I)$ by the
slice supremum estimate, and the floor costs a squared logarithm
of $1+z^2$. Use Jensen with the concave function
$\log^2(e_{\rm Euler}+x)$ and the outer average second moment
estimate from the automatic proof. In particular
$\overline{\sqrt I}\le K P\sqrt{L_*}$.

## 2. Test by the multiplier first

Pair the equation with $\psi V$. The leading clock term gives
exactly $\psi aB^2\operatorname{Var}_f(V)/n$ since
$\int VD=\operatorname{Var}_f(V)/n$. The time term including
endpoints costs $K/d$ in outer average units using bounded $V,V_u$.
For $(aT_l)_l$ integrate twice against the test, costing
$K(1+w^{-2})$ by the first derivative of $a$. For $2aB_0T_l$
integrate once, costing $KR(1+w^{-1})$. The $pT_l$ term costs
$K(1+\sqrt I)$ since $\int |T_l|\le K(1+\sqrt I)$.
The $E$ term costs $KR$ and the distributional derivative of
$H_0$ costs $K(1+w^{-1}+\sqrt I)$ after one integration by parts.
Transfer the two derivatives of $J_l$ onto the test and the
factor derivative of $BJ$ onto $V$; the resulting costs are
$K(1+w^{-1}+R)$. The other factor terms cost a constant.
As $w^{-2}\le d^{-1}$, these estimates give
$\overline{\psi B^2\operatorname{Var}_f(V)}\le KP\sqrt{L_*}$.
They prove the first assertion and retain the cutoff for the
next test. Endpoint tests can be taken at regular dates tending
to the terminal date.

## 3. Return the variance budget to entropy

Test by $\psi L$ using the [weak chain rule](WEAK_CONDITIONAL_ENTROPY_CHAIN.md).
The three interior second-order terms give the usual centered
coercivity up to $K(1+\sqrt I)$ per slice. The time cutoff costs
$K L_*/d$ after dropping the terminal entropy. The price divergence
cutoff costs at most
$\epsilon\overline{\psi I}+K_\epsilon(1+w^{-2})L_*^2$
by direct Cauchy–Schwarz, but one can avoid the extra logarithm:
write $\int T_l L=(\int TL)_l-\mu$, $\mu=\int T f_l/f$.
Integrate the first term once more against $a\psi_l$ for cost
$K(w^{-1}+w^{-2})L_*$. The second costs
$\epsilon\overline{\psi I}+K_\epsilon w^{-2}$.

Use the same identity for $2aB_0 T_l$; the differentiated
coefficient and cutoff cost $KR(1+w^{-1})L_*$. Since
$\int f_l=0$, $|\mu|\le K\sqrt{\operatorname{Var}_f(V) I}$.
Thus the remaining contribution costs at most
$\epsilon\overline{\psi I}+K_\epsilon(1+P\sqrt{L_*})$
by Section 2 and bounded $e$. For the mixed drift use
$\int J_z L=-\int J(f_z/f-(\log\gamma)')$; the first part
is bounded by transferring the derivative of $f$ to
$s_{\rm fac}\sqrt{aV/n}$. This costs only $KR$ with $B$ included.

The bounded $p$ term and the integrated $\partial_l H_0$ term
cost at most $\epsilon\overline{\psi I}+K_\epsilon(L_*^2+
w^{-1} L_*+1)$: indeed $\int D_l L$ costs
$K(1+\sqrt I)\sqrt U$ and $\int D L_l$ costs $K\sqrt I$.
The $E$ term costs $KR L_*$. Finally
$$
 |\int D L|\le K\sqrt{\operatorname{Var}_f(V) U},
 \qquad
 \overline{\psi B^2|\int D L|}
 \le K\sqrt{P\sqrt{L_*}}\,R L_* .
$$
Absorb the small Fisher multiples and use $L_*\le KP$ to obtain
(1). The estimates use only local finiteness for the initial
integrations by parts.

## 4. Remaining scale gap

At $d=\tau/R^2$, $w=\tau^\alpha$ the new $P$ is comparable
to $R^2/\tau$. Thus (1) cannot replace the shrinking-window
hypothesis. The variance saving above is effective when
$dR^2$ and $wR$ are large. The earlier automatic bound remains
available when it is smaller. The estimate is not a proof of
nonlinear uniqueness under the existence assumptions and has
not been checked in Lean.
