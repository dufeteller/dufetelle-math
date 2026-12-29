# Entropy fluxes without a conditional density envelope

Use the classical setting and transported probability reference of
[scalar-clock transport](TRANSPORTED_RECTANGLE_ENTROPY.md). Keep the
same decay assumptions for both profiles and their derivatives, so
the entropy fluxes below have zero boundary terms in the factor.
The following alternative does not compare $f/h$ pointwise. It adds
a scalar derivative test and uses score integrals against both laws.

## 1. A product identity for all three troublesome terms

Write $e=f\log(f/h)-f+h$, $H=\int e$, $L=\log(f/h)$ and
$G_*=\int(f+h)|\nabla\log h|^2$, integrating in the factor.
For either spatial derivative $\partial$ and any smooth multiplier $g$,
$$
 L\partial(gf)=\partial(ge)+(f-h)(\partial g+g\partial\log h).
 \tag{1}
$$
Indeed $\partial e=L\partial f-(f-h)\partial\log h$.
In particular derivatives of the conditional normalizer outside
the divergence multiply $f-h$, **not** $fL$.

Set $g=V/n_f$, $j=s\sqrt v$, $P=a_l+2aB+ka$.
Then $|g_l|\le K(1+\sqrt I)$ by differentiating $n_f$, and
$|j_z|\le K$. For either $(g,\partial_l)$ or $(j,\partial_z)$,
the integrated remainder in (1) has absolute value at most
$$
 K\sqrt H(1+\sqrt I+\sqrt{G_*}).
$$
This follows from $\int|f-h|\le\sqrt{2H}$ and
$\int(f-h)^2/(f+h)\le2H$ by the square-root entropy bound.
Both flux integrals $\int ge,\int je$ are bounded by $K H$.

## 2. The localized inequality

Take a nonnegative smooth compact price weight $\psi=\beta^{2m}$
where $0\le\beta\le1$, $m\ge2$. In the entropy test of the parent
equation, the two price terms containing the undifferentiated
logarithm combine to
$$
 \int D\int L\partial_l(gf)\,dz\,dl,\qquad
 D=\psi P-a\psi'.
$$
The interior term $-\int\psi a L_l\partial_l(gf)$ stays in the
centered dissipation. By (1) the flux costs at most
$K\int |D'|H$. The remainder costs at most
$$
 \epsilon\int\psi I+K_\epsilon\int\psi(1+G_*)
 +K_\epsilon\int (D^2/\psi)H,
$$
taking the quotient as zero on the zero set. For the mixed
term $2\rho B\psi\int L J_z$, the entropy flux integrates to zero
in the factor. The same remainder bound applies with $D$ replaced
by $2\rho B\psi$. This handles all occurrences of the bare test
logarithm except the clock, already estimated by (2) of the parent
note. The interior terms, including $J_l$, retain exactly the
centered coercivity proved in [rectangle entropy](CONDITIONAL_RECTANGLE_ENTROPY.md)
with reference scores controlled by $G_*$.

In particular if $|B|\le K R$ and $|C|+|P_l|\le K R^2$, then
$$
 \frac{d}{du}\int\psi H+c\int\psi I
 \le K\int\psi(1+G_*)+
 K\int (R^2\psi+|\psi''|+|\psi'|^2/\psi)H. \tag{2}
$$
Here $|P|\le K R$ and $R|\psi'|$ is absorbed by the last
parenthesis. The additional price derivative is explicit:
$P_l=2C+a B_l-aB^2-kaB$ by the scalar equation.
Thus a bound on $B_l$ suffices with the parent scalar bounds.

## 3. Closing the cutoff with polynomial averaged entropy

Use $w=\tau^\alpha$, $d=\tau/R^2$, $u_0=1-d$, spatial averages
on $|l|\le8w$ and time averages over $[u_0,1]$. Assume
$$
 [H(u_0)]\le Kd\tau^{-\delta}/w,\qquad
 \overline{[G_*]}\le K\tau^{-\delta}/w,\qquad
 \overline{[H]}\le K R^p\tau^{-p}
 \tag{3}
$$
for some fixed finite $p\ge0$. The last condition can be limited
to the cutoff annulus, with its integral normalized by $16w$.
There is no test on the second log moment $U$.

Choose $\beta=1$ on $|l|\le4w$, supported inside the outer
interval, with derivatives bounded by $K/w,K/w^2$. Then
$$
 |\psi''|+|\psi'|^2/\psi
 \le K_m w^{-2}\beta^{2m-2}
 \le K_m d^{-1}[\psi+(d/w^2)^m].
$$
Apply the second bound only on the cutoff annulus. Since
$R^2d=\tau$, Gronwall in (2) over length $d$ costs a fixed
factor. Integrate the dissipation and divide by $d$ to obtain
$$
 \frac1d\int_{u_0}^1\int_{|l|\le4w} I
 \le K_m\left[\tau^{-\delta}
 +R^{p+2-2m}\tau^{\alpha-1-p+m(1-2\alpha)}\right].
$$
Choose $2m\ge p+2$ and $\alpha-1-p+m(1-2\alpha)\ge-\delta$,
possible since $\alpha<1/2$. This gives the shrinking-rectangle
condition. The one-date uniqueness and subsequent path restart
therefore apply under all other parent assumptions.

## 4. A check with an unbounded ratio

In base units take deterministic unit target, constant multiplier,
unit factor diffusion, zero factor drift and zero correlation from
a joint point. Then $f=N(0,u)$ in the factor and (1) of the parent
note keeps $h=N(0,u_0)$ fixed. For every $u>u_0$,
$f/h=\sqrt{u_0/u}\exp((1/u_0-1/u)z^2/2)$ is unbounded.
Nevertheless $H(u_0)=0$,
$H(u)=(u/u_0-1-\log(u/u_0))/2$ and
$G_*=(u+u_0)/u_0^2$ are uniformly bounded as $u_0\ge3/4$.
The Gaussian price has $B_l=-1/u$, $|B|\le K R$ and
$|C|\le K R^2$ on the rectangle. Thus these particular references
satisfy the new tests despite violating the envelope. This does
not assert that no other reference could satisfy the old tests.

The criterion still needs the initial entropy approximation,
reference score and scalar controls. These are not consequences
established here of (H), (L), (C). The argument is classical,
with no weak chain rule or Lean verification claimed.
