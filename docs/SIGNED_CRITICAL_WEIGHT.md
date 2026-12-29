# A signed criterion at critical weight growth

Keep the setup of [two-weight entrance](TWO_WEIGHT_EXACT_ENTRANCE.md),
including its polynomial conditional moment (1), polynomial weight
bound and local strip regularity. Replace its subcritical derivative
estimate by
$$
 t(|\phi_t|+|\nabla\phi|^2)\le C R^2,\qquad
 \phi=\log w,\quad R^2=1+(x-x_0)^2/t .
$$
For this calculation take $r=\pi_2=1/w$ exactly, with the assumed
weight bounds, and assume $V$ uniformly Lipschitz in the factor.
The following *signed* condition suffices even for a large absolute
derivative constant. It is an additional condition, not automatic.

## 1. Exact rank correction

Use the notation of [conditional symmetrization](APPROXIMATE_CONDITIONAL_SYMMETRIZER.md)
and the right-tail signs from [dissipative entrance](DISSIPATIVE_TUBE_ENTRANCE.md).
Set $v=aV/n_1$, $B=b-(s^2)_y/2$, $J=\int Vd\,dy$,
$D=d-rJ/n_2$, and
$$
 k=1/n_2-1/(\sqrt{n_2}(\sqrt{n_1}+\sqrt{n_2})).
$$
Then $Z=vD$, $C_0=\rho s\sqrt v(D+rJk)$.
Define $U=\sqrt w P$, $H=\sqrt{wv}D$, $G=s\sqrt w P_y$.
Throughout this section integrate in $y$ at fixed price and time.
Since $\int d=0$, $J=-n_2\int \sqrt{r/v}\,H$.
In the energy derivative the mixed rank term is exactly
$$
 2\rho k J\int s\sqrt v(P_y+\phi_yP)
 =-2\rho k n_2\left(\int\sqrt{r/v}\,H\right)
 \int \sqrt r\, [s\sqrt v\,\phi_y-(s\sqrt v)_y]U .
$$
Here the integration by parts is legitimate since $P,P_y$ are
integrable in the factor by $\int r=1$. No price derivative of $v$
appears.

Define on the pair $(H,G)$ the matrix
$Q=\left(\begin{smallmatrix}1&-\rho\\-\rho&1\end{smallmatrix}\right)$.
For any test $U$ set
$$
 \begin{aligned}
 L_1(U)&=[\sqrt v(\phi_x-1)+2\rho s\phi_y]U\\
 &\quad-2\rho k n_2\sqrt{r/v}
 \int\sqrt r\,[s\sqrt v\,\phi_y-(s\sqrt v)_y]U,\\
 L_2(U)&=(2B/s-s\phi_y)U,\qquad L=(L_1,L_2).
 \end{aligned}
$$
The full price-slice contribution to the derivative of $\int wP^2$
is therefore
$$
 \int(\phi_t+2B\phi_y)U^2
 -\langle (H,G),Q(H,G)\rangle+\langle (H,G),L(U)\rangle .
$$
The linear part includes the price drift and both factor drift
terms. In particular treating the mixed rank correction as zero
would miss a term involving the factor derivative of the weight.

## 2. A test that retains the sign

Fix $0<\eta<1$. Suppose for every $U\in L^2(dy)$ the following
holds almost everywhere in price and time:
$$
 \int(\phi_t+2B\phi_y)U^2+
 \frac{\langle L(U),Q^{-1}L(U)\rangle}{4(1-\eta)}
 \le \frac{C}{t}\|U\|_2^2 . \tag{1}
$$
For a reference-only test impose this uniformly in the scalar $n_1$
over the allowed multiplier range. Completing the square preserves
$\eta\langle(H,G),Q(H,G)\rangle$ as dissipation, which controls
both weighted gradient norms by the correlation gap and
$\|d\|_w\le2\|D\|_w$. With a price cutoff the extra derivative term
is $2\int\chi\chi' wPZ$, absorbed into half this retained dissipation
and $C\int|\chi'|^2wP^2$. Passing to the price limit on positive
strips by the polynomial-weight tails gives $E'\le CE/t$ in
integrated form. The exponential entrance estimate in Section 2
of the parent note uses no derivative bound on the second weight.
It therefore gives $E(t)\le C'\exp(-c t^{-2\kappa})$ near zero.
Grönwall from $s>0$ costs only $(t/s)^C$, so $E(t)=0$ upon sending
$s$ down to zero. The previous fixed-mean cylinder restart gives
path uniqueness.

For $\rho=0$ a simple sufficient test is the pointwise inequality
$$
 \phi_t+2B\phi_y+
 \frac{v(\phi_x-1)^2+(2B/s-s\phi_y)^2}{4(1-\eta)}
 \le C/t .
$$
The price term can actually be projected off $\sqrt{vr}$ before
taking its squared norm because $\int\sqrt{vr}\,H=\int vD=0$.
For general correlation the minimum over additions of a scalar
multiple of $(\sqrt{vr},0)$ to $L(U)$ likewise improves (1).

The signed criterion does not establish the unrestricted critical
case. In particular an exact inverse conditional density with
Gaussian factor tails generally exceeds the polynomial weight bound.
A controlled approximation or a separate tail argument is then
necessary. No Lean verification is claimed.


## 3. Necessary extension to an approximate weight

In fact with bounded factor coefficients an exact polynomial inverse
on a whole strip is impossible: it would give a polynomial lower
tail after integration over a bounded price interval of positive
mass, contradicting the sub-Gaussian factor tail. Sections 1–2
supply the algebra for the following usable approximate version.

Use the parent approximate density $r$ with error $\epsilon$.
In the definitions replace $D$ by $d-rJ/n_r$, where $n_r=\int Vr$,
replace $k$ by $1/n_r-1/(\sqrt{n_2}(\sqrt{n_1}+\sqrt{n_2}))$
and replace the prefactor $k n_2$ in $L_1$ by $k n_r$.
The two displayed flux decompositions now have additive errors
$Z_e,C_e$ of weighted norm at most $C\epsilon\|H\|_2$ by the
parent approximation estimate. The errors in the energy derivative are
$$
 \int w[-d Z_e+2P_y C_e+(\phi_x-1)P Z_e+2\phi_y P C_e].
$$
They are bounded above by
$$
 C\epsilon(\|H\|_2^2+\|G\|_2^2)
 +C\epsilon\|H\|_2\|(1+|\nabla\phi|)U\|_2 .
$$
Take $\epsilon$ sufficiently small compared with $\eta$ and
the gap. Young bounds this by half the retained dissipation plus
$C_*\epsilon^2\eta^{-1}\int(1+|\nabla\phi|)^2U^2$,
where $C_*$ depends only on the fixed ellipticity, contrast and
correlation bounds. **Add this last potential to the left of (1)**.
With that strengthened test the entire cutoff and entrance proof
applies to approximate weights with polynomial growth. This version
avoids the incompatible exact-tail requirement. Smallness of the
approximation alone does not justify dropping the added potential.
