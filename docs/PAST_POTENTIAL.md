# A past heat test and an entropy route to its hypothesis

Use the coefficient and uniform tail assumptions of the
[critical proxy criterion](CRITICAL_PROXY.md). The [heat potential
test](HEAT_POTENTIAL.md) can also look into the past. This matters for
entropy, whose dissipation has the favorable sign in a forward equation.

[PastPotential.lean](../LSV/Calibration/Comparison/PastPotential.lean)
checks the reversed signs, terminal cost, integrated estimate given the
test balance, splitting of the loss, principal entropy algebra and the
last scalar window inequality. The PDE and heat kernel arguments below
are analytical.

## The terminal term

Let $G_s$ denote the heat kernel of $\partial_{xx}$ and put

$$
k_h^-(r)=\operatorname*{ess\,sup}_{t,x}
\int_0^r(G_s*h(t-s,\cdot))(x)\,ds,
$$

extending the nonnegative loss by zero. Write $k^+$ for the future
version in the heat potential note. In that criterion one may replace
the hypothesis by a decomposition $h=h_-+h_+$ into nonnegative losses
with $k^-_{h_-}(r)+k^+_{h_+}(r)\to0$.
In particular the past test alone suffices.

Indeed let $2U_t=\partial_xJ+\partial_yL+S$ in the energy class of
that note on $[a,b]$. Denote the integral of
$U^2+U_x^2+U_y^2+J^2+L^2+S^2$ by $E$. Then

$$
\int h U^2\le k_h^-(b-a)\left(2\|U(b)\|_2^2+6 E\right).
$$

For a smooth source take $p_t-p_{xx}=h$, $p(a)=0$ by forward heat
integration, $0\le p\le d$ for $d>k_h^-(b-a)$, and
$\psi=2dp-p^2/2$. Integrating the chain rule gives

$$
\int ((2d-p)h+p_x^2)U^2
=\int\psi(b) U(b)^2+\int\psi(U_xJ+U_yL-US)
 +\int(2d-p)p_x U(2U_x+J).
$$

The terminal term is bounded by $2d^2\|U(b)\|_2^2$. Apply the previous
square completion with $-J,-L,-S$, divide by $d$, and pass from positive
convolutions of the loss by Fatou as before. Both potentials contract
under positive convolution. The terminal term is already controlled
by the supremum in the slab energy, including for any intermediate
terminal date. Thus the same approximation and finite partition proof
gives equality at every date, followed by the fixed-denominator
cylinder comparison for paths.

For a concrete distinction take $h(t,x)=1_{0<t<e^{-2}}1_{|x|<\sqrt t}
/(t\sqrt{\log(1/t)})$. This is integrable but its $3/2$ power is not.
The future potential diverges by the lower bound on later heat mass
used in the preceding note, integrating $1/(s\sqrt{\log(1/s)})$
over $[t,r/2]$ as $t\downarrow0$. For terminal time $t\le2r$ the past
potential is at most

$$
\frac{C}{\sqrt{\log(1/(2r))}}\int_0^t
\frac{du}{\sqrt{u(t-u)}} .
$$

For $t>2r$ the contributing times exceed $r$ and the supremum bound
of the source there is $1/(r\sqrt{\log(1/r)})$ for small $r$.
Hence the past potential vanishes uniformly. This example tests
loss classes only.

## A sufficient scalar entropy condition

Work on a bounded open positive-time price rectangle containing the
closure of the nonlinear region in its interior. In addition to the
critical note's coefficient bounds, assume there that $q$ is bounded
above and away from zero, $q_x$ is bounded, and $V,d,\rho$ are uniformly
Lipschitz in price. Use a fixed smooth positive probability density
$\pi(y)$ with bounded logarithmic derivative. Suppose the reference
conditional density $P$ admits the entropy calculation below, including
vanishing factor boundary terms. For example assume positivity,
classical equations on the rectangle and sufficient decay and
integrability for the displayed differentiation and integrations.
Only the resulting local distributional entropy inequality and the
weak score calculus are needed. Write

$$
M=\int VP,\quad H=VP/M,\quad H_\pi=V\pi/\int V\pi,\quad
F=q\int P\log(P/\pi),\quad G=\int H\log(H/H_\pi),\quad
R=aqG/2-F .
$$

Assume $F,G$ bounded on the rectangle, $F$ uniformly continuous there,
and $R$ uniformly Dini continuous **in price** there, meaning that its
spatial modulus $\omega$ satisfies $\int_0^1\omega(r)\,dr/r<\infty$.
Uniform continuity of $F$ may be replaced by the one-sided upper heat
increment bound used below. These are additional scalar conditions.
No continuity of all the conditional laws or uniform upper bound
on their density derivatives is invoked in the heat argument.

### Local entropy inequality

Put $u=\partial_x\log P$, $v=\partial_y\log(P/\pi)$,
$m=\int H u$, $s=\sqrt{aV/M}$, $\eta=\sqrt d$, $c=\rho s\eta$,
and $p=qP$. Then, for constants $c_0>0,C_0<\infty$,

$$
F_t\le \partial_{xx}(aqG/2)+\partial_x B+C_0-c_0 I,
\qquad I=\int P u^2,\quad |B|\le C_0 .
$$

Here is the calculation. The derivative of $F$ pairs $p_t$ with
$\log(P/\pi)$ since the total price mass is $q$. Split twice the
mixed derivative as in [the signed split](ENTROPY_SPLIT.md).
The price divergence in $2F_t$ is the derivative of

$$
\int \log(P/\pi)\left[(\partial_x+1)(s^2p)-2\partial_y(cp)\right]dy .
$$

The mixed part reduces to $2\int cpv=-2\int p(c_y+c\,\partial_y\log\pi)$,
which is bounded. The price part is
$(\partial_x+1)(aq)\int H\log(P/\pi)+aq\int H_x\log(P/\pi)$.
The first integral differs from $G$ by a bounded log ratio, and the
second is $G_x+\int H\,\partial_x\log H_\pi$ because the two logarithms
differ by a factor-independent term. Thus the divergence flux is
$(aqG)_x+2B$ with bounded $B$.

In the remaining terms, $M_x/M=m+\int H\,\partial_x\log V$.
The leading products subtracted from $2F_t$ are the $P$-averages
times $q$ of

$$
s^2u(u-m)+d v^2+4c v(u-m/2)-2cuv .
$$

The signed split turns this into the elliptic form on
$(s(u-m),\eta v)$ plus $m s^2(u-m)$, whose mean vanishes exactly.
Every discarded product is bounded in absolute value by
$C\int P(|u|+|v|)$ using the stated coefficient, price and reference
bounds. Since $\int P u=0$, one has $\int P(u-m)^2=I+m^2$.
Absorb the linear terms by the strict gap and uniform ellipticity.
This proves the inequality without a small-contrast restriction.

### From the two entropies to the past potential

Rewrite the inequality as
$F_t-F_{xx}\le R_{xx}+\partial_x B+C_0-c_0 I$.
For local use multiply by a smooth nonnegative cutoff equal to one on
a smaller rectangle containing the nonlinear region, and supported
strictly inside the original one. After the product rule the new
second-order field is the cutoff times $R$, the new entropy is the
cutoff times $F$, and all extra terms are bounded or derivatives in
price of bounded functions. For example terms with $F_x$ are rewritten
using $\chi_x F_x=(\chi_x F)_x-\chi_{xx}F$. Extend the cut fields by
zero. Denote the cut quantities by the same symbols, with $I$ also
multiplied by the cutoff.

Forward heat integration on $[t-r,t]$ yields

$$
c_0\int_0^r G_s*I(t-s)\,ds
\le G_r*F(t-r)-F(t)
+\int_0^r (\partial_{xx}G_s)*R(t-s)\,ds+C(\sqrt r+r).
$$

This follows first by positive convolution of the distributional
inequality, then by Fatou and the uniform bounds. The upper part of
the first difference tends uniformly to zero by continuity. Only
this upper bound is needed. The second derivative kernel integrates
to zero. After subtracting $R(t-s,x)$, its term is bounded by

$$
\int_{\mathbb R}|G_1''(z)|\int_0^r
\omega(\sqrt s\,|z|)\,\frac{ds}{s}\,dz .
$$

Extend the modulus by a bounded majorant at large distances.
The inner integral is $2\int_0^{\sqrt r |z|}\omega(u)\,du/u$.
It tends to zero and is dominated for $r\le1$ by a constant times
$1+\log(1+|z|)$, integrable against the Gaussian derivative.
The past potential is therefore small. Apply the conditional test
quotient estimates on the smaller rectangle and the past criterion
above. This proves first equality of joint laws and then path laws
under the stated extra hypotheses. Finiteness of the integrated
dissipation alone has not supplied either scalar modulus.
