# Nonlinear uniqueness by cumulative multiplier thresholds

This is a separate sufficient theorem. It makes **no regularity,
closeness, moment or small oscillation assumption on conditional
laws**. The tradeoff is a contrast bound and assumptions on the
factor dependence of the multiplier.

## 1. Statement

Use the calibrated log-price model
$$
 dX=-v_i\,dt/2+\sqrt{v_i}\,dW,\quad
 v_i=a(t,X)V(t,X,Y)/n_i(t,X),\qquad
 dY=b(t,Y)dt+s(t,Y)dB,\quad d[W,B]=\rho(t)dt ,
$$
where $n_i=E_i[V\mid X]$ at that date. Let $X_0=x_0$ and
let $Y_0$ have any common probability law. Suppose:

* $a$ is measurable bounded and uniformly positive, $|\rho|\le\rho_*<1$.
  The autonomous $b,s$ are bounded with bounded first two factor
  derivatives, $s$ uniformly positive.
* $0<m\le V\le M$ with $\log(M/m)<2$. The first two factor
  derivatives are bounded. Write $V=c(t,x)+v_0(t,x,y)$ with
  $c\in[m,M]$. Assume $c,V$ Lipschitz in time and price, and
  $\sup_{t,x}\|V_{yy}\|_{L^2(dy)}<\infty$ and $v_0$ Lipschitz in these variables as an $L^2(dy)$ valued map.
  Assume $\|v_0\|_2$ uniformly bounded and
  $\sup_{t,x}\|\min(h,|v_0|)\|_2\to0$ as $h\downarrow0$.
  For example the latter conditions hold for smooth bounded
  perturbations supported in a fixed compact factor interval.
  Uniform boundedness in $L^p(dy)$ for some $0<p<2$ also implies
  the last limit by $\min(h,|v_0|)^2\le h^{2-p}|v_0|^p$.

Then any two calibrated weak solutions have the same continuous
path law. The smoothness in price and time can in this proof be
imposed on the normalized shape after division by any bounded
uniformly positive measurable scalar multiplier of $(t,x)$,
since this leaves the model unchanged.

## 2. A common coercive form in the value variable

Let $[A,B]$ be a slightly enlarged positive interval about $[m,M]$
with $\log(B/A)<2$. For $G\in L^2[A,B]$, $J_0=-\int_A^B G$,
and any cumulative distribution function $F$ of a probability
supported in this interval, define
$$
 (\mathcal L_F G)(z)=zG(z)-\int_A^z G(u)du-J_0 F(z).
$$
Uniformly in $F$,
$$
 \int G\mathcal L_FG\ge A(1-\tfrac12\log(B/A))\int G^2 . \tag{1}
$$
Indeed it suffices by averaging to take $F=1_{z\ge p}$.
The left side is exactly
$$
 \int zG^2-\tfrac12(\int_A^p G)^2+\tfrac12(\int_p^B G)^2 .
$$
Use weighted Cauchy–Schwarz on the negative square only.
No relation between $G$ and the distribution is needed.

## 3. The unweighted resolvent estimate

Use [scalar identification](ONE_SIDED_TUBE_ENTRANCE.md) and the
[fixed resolvent product identity](FIXED_FACTOR_RESOLVENT.md).
Write $d=q(\pi_1-\pi_2)$, $P$ for its right price tail, and
$D=S d=-U_x$, $U=SP$, where $S$ convolves in the factor with
$(2e)^{-1}\exp(-|y|/e)$ for small fixed $e>0$. Use unweighted
$L^2(dy)$ throughout. Both $d$ and $P$ have zero total factor
mass at each price: for $P$ use equality of price marginals.
The common autonomous factor law also gives the opposite left
tail representation. Write $J=\langle d,V\rangle$, $J_0=\int VD$.
For each fixed $e$, $D$ is integrable in the factor. We use
$$
 |J-J_0|\le K e^2\|D\|_2,\qquad |J_0|\le K\|D\|_2. \tag{2}
$$
For the first bound we use
$\sup_{t,x}\|V_{yy}\|_{L^2(dy)}<\infty$, which follows in the
fixed compact support example. Apply the inverse resolvent to $v_0$,
using $v_0\in H^2$ by interpolation. Constants disappear by zero mass.

Let $Z=v_1p_1-v_2p_2$ and $C_0=\rho s(\sqrt{v_1}p_1-\sqrt{v_2}p_2)$
be measure fluxes, and $\mu=V\pi_2/n_2$ a probability. Put $k=a/n_1$.
Then
$$
 SZ=k(VD-J S\mu)+O_{L^2}(e\|D\|_2).
$$
The mixed flux has principal part $\rho s\sqrt{kV}D$, with error
bounded by $K(e\|D\|_2+e^{-1/2}|J|)$, since its rank-one part
before smoothing is $J$ times a bounded multiple of $\pi_2$, and
$\|K_e\|_2=O(e^{-1/2})$. Similarly $\|S\mu\|_2\le K e^{-1/2}$.
The price and mixed commutators follow from the parent product
identity. The smoothed equation is
$$
 2U_t=-\partial_x SZ-SZ-2\partial_y SC_0+
 \partial_y\{\partial_y S(s^2P)-2S(bP)\}.
$$
Here the braces equal $s^2U_y+O_{L^2}(\|U\|_2)$.
The correlation gap and Young's inequality therefore give, with
spatial norms now including price,
$$
 (\|U\|^2)' + c_1(\|D\|^2+\|U_y\|^2)
 \le K_1 e^{-1}\|J_0\|^2+K_e\|U\|^2. \tag{3}
$$
The constants $c_1,K_1$ are independent of small $e$.

## 4. Apply the thresholds to the smoothed difference

Let $\xi$ have a fixed smooth symmetric probability density supported
in $[-1,1]$. Use $e$ smaller than the interval enlargement.
For $A\le z\le B$ set
$$
 \psi_z(y)=\Pr(V(t,x,y)+e\xi\le z)-\Pr(c(t,x)+e\xi\le z),
 \quad G(z)=\int\psi_z D,\quad H(z)=\int\psi_z U.
$$
The second term makes the tests square integrable and does not
affect either pairing. Fubini gives $-\int_A^B G=J_0$ exactly.
For the estimates with time and price derivatives assume the maps
$\psi$ have bounded weak first derivatives in $t,x$ valued in
$L^2(dz\,dy)$ for fixed $e$. This follows from the stated Lipschitz
assumptions by the mean value theorem applied to the smooth CDF
and its derivative. Likewise $\partial_y\psi$ is square integrable
with uniform bound for fixed $e$ since $\partial_y v_0$ is.
In addition
$$
 \|\psi\|_{L^2(dz\,dy)}=o(e^{-1/2}).
$$
Indeed the squared threshold difference integrated in $z$ is
bounded by $K\min(|v_0|,|v_0|^2/e)$ using translations of a
smoothed step. Multiplication by $e$ gives a bound by
$K\min(e|v_0|,|v_0|^2)$, whose integral tends uniformly to zero
by Cauchy–Schwarz and the small-value assumption.

Let $F$ be the distribution function of $V(t,x,Y)+e\xi$ for
$Y$ of law $S\mu$ independent of $\xi$. Then
$$
 \int\psi_z SZ=k\mathcal L_F G(z)+E(z),\qquad
 \|E\|_{L^2(dz)}=o(\sqrt e)\|D\|_2 . \tag{4}
$$
To check this, replace $SZ$ by $k(VD-J_0 S\mu)$ using (2).
The error before testing is $O(e)\|D\|_2$, so the preceding
threshold norm suffices. The replacement has zero mass. The
truncated first moment of $V+e\xi$ against $D$ is exactly
$zG(z)-\int_A^z G$. To recover the truncated moment of $V$ alone,
subtract $\int D(y) E[e\xi 1_{V+e\xi\le z}]dy$.
Subtracting the same test at $c$ is free. The squared $L^2(dz)$
distance of these two translated test functions is bounded by
$K e\min(e^2,|v_0|^2)$: the function has height $O(e)$,
support of length $2e$ and bounded derivative. Integration in
$y$ proves (4).

## 5. Combine the two energies

Differentiate the $H$ energy using the smoothed equation.
$H_x=-G+\int\psi_x U$. Integrating the price derivative by
parts therefore gives the principal term
$-\int G(z)\int\psi_z SZ\,dy\,dz\,dx$.
All other terms are bounded by
$$
 K_e\|U\|(\|U\|+\|D\|+\|U_y\|).
$$
Indeed derivatives of the test or the price derivative falling
on its coefficients pair with $U$ or $H$; in the mixed and factor
terms integrate once in the factor onto $\psi$. The flux norms
are bounded by $K_e(\|D\|+\|U_y\|+\|U\|)$ by (2)–(3)'s flux
estimates. Thus (1) and (4) give
$$
 (\|H\|^2)' + c_2\|G\|^2
 \le o(e)\|D\|^2+K_e\|U\|(\|U\|+\|D\|+\|U_y\|),
$$
where $c_2>0$ is independent of $e$. Multiply by $L/e$ with
$L$ fixed large enough that $L c_2>2K_1(B-A)$, since
$\|J_0\|^2\le(B-A)\|G\|^2$. Take $e$ small only after fixing
$L$, and absorb the remaining mixed terms by Young at fixed $e$.
This yields
$$
 (\|U\|^2+(L/e)\|H\|^2)'\le K_{e,L}\|U\|^2 .
$$

All tests hold on positive strips by the Hilbert space energy
identity: $D,SZ,SC_0$ are square integrable there by convolution
of finite factor measures bounded in mass by $K q$ and scalar
space-time $L^2$. Both $U,U_y$ have slice norms bounded by
$K_e\exp(-c|x-x_0|^2/t)$ by the outward price probabilities.
Thus $U$ lies in spatial $H^1$ with time derivative in its dual.
For $H$ use the corresponding price Sobolev space with values in
$L^2(dz)$, testing the distributional equation via the bounded
kernel operators and their stated derivatives. These tests can
also be obtained by cutoff and spatial approximation. Both initial
squared norms are $O_e(\sqrt t)$ since the threshold operator
is bounded. Gronwall from zero gives $U=0$, hence $P=0$ by
resolvent inversion. This yields equality of state laws at every
date by weak continuity. With common conditional means the
fixed-mean cylinder restart applies separately: alternatively
repeat (3) for dominated cylinder differences with identical
frozen coefficients, where the rank term is absent and no
threshold estimate is needed. The cylinder weights at the restart
date have equal state law by induction, and the factor marginals
agree by autonomy. For that restart the price marginal differences
need not vanish: the linear resolvent estimate uses neither
zero slice mass nor (2). The initial tail is zero at the restart
by equality of the weighted state laws, and continuity of the
smoothed tails in $L^2$ follows from weak continuity, the outward
tail bound and continuity of translations of $K_e$ in $L^2$
(at almost every price the limiting measure has no atom).
Thus the continuous path laws agree.

This analytical proof retains a contrast threshold and spatial
tail conditions on the multiplier, as well as uniform ellipticity.
It is not the requested full (H), (L), (C) result or a Lean certificate.
