# Recovering an unbounded scale by a scalar moment equation

This extends [diagonal identification](TWO_LAW_DIAGONAL.md) without
using either endpoint of the multiplier support. It is conditional
on the diagonal test there, or on weaker moment identities below.

## 1. Assumptions and exact balance

Take a common point start in price and multiplier $U_0=u_0>0$.
Suppose the positive multiplier itself has dynamics
$$
 dU=g(t,X,U)\,dt+\xi\,dB,\qquad
 d\langle X,U\rangle_t=\sqrt{a(t,X)U/n_i(t,X)}\,c(t,X,U)\,dt
$$
in law $i$, where $n_i=E_i[U\mid X]$ and $X$ has the calibrated
log price dynamics of the diagonal note. Thus $c$ includes
correlation. A known positive deterministic multiplier of $U$
in the price variance cancels in calibration. Use the common
price density $q$ and assume $E_i|U_t-u_0|\to0$.
Write $R_i$ for the conditional law of $U/n_i$ and impose
$$
 R_1[z^2]=R_2[z^2]=r_2<\infty,\qquad A=a r_2.
$$
This follows from the diagonal test if the moments are finite.
Set $w=q(n_1-n_2)$ and
$$
 G=q(R_1[g(n_1z)]-R_2[g(n_2z)]),\qquad
 C=q\sqrt a(R_1[\sqrt z\,c(n_1z)]-R_2[\sqrt z\,c(n_2z)]).
$$
Suppress the common time and price arguments. Itô's formula on
$U\phi(X)$ for compactly supported smooth $\phi$ gives
$$
 \partial_t w=\tfrac12\partial_{xx}(Aw)+\partial_x(Aw/2-C)+G. \tag{1}
$$
Indeed the conditional expectation of $U(U/n_i)$ is $n_i r_2$.
Assume the individual product identities are justified by
integrability, for example true martingale test terms and integrable
drift terms. No derivative of $a$ in time is used.

## 2. Sufficient regularity and contraction

Use these explicit extra conditions on every positive time strip:
$w,Aw$ are locally in $L^2_t H^1_x$, $C,G$ locally square
integrable, and $w,Aw,C,G$ globally integrable in space-time.
Assume $A\ge a_->0$, and locally
$$
 |\partial_x(Aw)-A\partial_xw|\le B|w|,
 \qquad B^2/A\in L^1_{\rm loc},\qquad
 C^2\le K |w|,\quad K/A\in L^1_{\rm loc}.
$$
Here $B,K$ are nonnegative functions. For instance a bounded
spatial derivative of $A$ on compact strips suffices for the first
estimate. Suppose also that $\sup_t E_i U_t<\infty$ and
$$
 \operatorname{sgn}(w)G\le
 L(t)\big[|w|+q\,\omega(|w|/q)\big],
 \quad L\ge0,\quad L\in L^1(0,T),
$$
where $\omega$ is increasing concave, $\omega(0)=0$ and
$\int_{0+}du/(u+\omega(u))=\infty$. Use zero on null price
sections. Then $w=0$ almost everywhere.

For proof take a convex smooth approximation $\psi_\epsilon$ of
absolute value with derivative zero at zero, bounded by one in
modulus, and second derivative bounded by
$C_0\epsilon^{-1}1_{|w|\le\epsilon}$. Such approximations follow
by even mollification and subtraction of the value at zero.
Test (1) with $\chi\psi_\epsilon'(w)$ for a nonnegative compact
smooth spatial cutoff. The local time chain rule applies since
(1) puts $w_t$ locally in $L^2_t H^{-1}_x$. Equivalently use
time averages before passing to the limit at fixed $\epsilon$.
For the terms containing $\chi\psi_\epsilon''$ retain
$-A|w_x|^2/2$ from the diffusion. Young bounds the total from
above by a constant times
$$
 \chi\psi_\epsilon''(w)
 \left[B^2 w^2/A+A w^2+C^2/A\right].
$$
These integrals tend to zero. The first is bounded by
$C\epsilon B^2/A$, the second by $C|Aw|1_{|w|\le\epsilon}$,
and the last by $C(K/A)1_{0<|w|\le\epsilon}$ since $C=0$ at
$w=0$. This last cancellation allows a square-root modulus.
The cutoff diffusion term tends to
$-\chi'\partial_x|Aw|/2$ under integration because $A>0$.
Integrate once more by parts. The other cutoff terms cost at
most $|\chi'|(|Aw|/2+|C|)$. Taking expanding cutoffs with bounded
derivatives and using strip integrability gives, for almost all
$0<s<t$ and $D(t)=\int |w(t,x)|dx$,
$$
 D(t)\le D(s)+\int_s^t L(u)[D(u)+\omega(D(u))]\,du
$$
by Jensen under the probability $q\,dx$.
The trace follows from $D(s)\le\sum_i E_i|U_s-u_0|$.
Osgood's inequality gives the assertion. With fixed-mean
uniqueness in law, equality of the joint trajectory laws follows
separately by replacing the two mean versions off a common null
set. Under equality of $R_i$ the joint marginals of $(X,U)$
already coincide at almost every date and then at every date
by weak continuity.

## 3. Two full-support applications, conditional on the strip inputs

For affine $g=\gamma_0+\gamma_1 U$ with bounded coefficients and
$c=\gamma_2\sqrt U$ with bounded $\gamma_2$, one has
$G=\gamma_1w$ and
$$
 C=q\sqrt a\,\gamma_2(\sqrt{n_1}-\sqrt{n_2}),\qquad
 C^2\le \|a\gamma_2^2\|_\infty q |w|.
$$
Thus **only equality of the normalized second moments** is needed,
not equality of all diagonal transforms. This includes the CIR
variance equation. If $r_2$ is common, then
$E_i[(U/n_i-1)^2\mid X]=r_2-1$ is the same for both candidates.

For $U=e^Y$ with $dY=(\mu-\lambda Y)dt+\sigma dB$ and bounded
coefficients, $\lambda\ge0$, take $c=\rho\sigma U$ and
$g=U(\mu+\sigma^2/2-\lambda\log U)$ with coefficients depending
only on time and price. In addition to $r_2$, assume common
$R_i[z^{3/2}]$ and $R_i[z\log z]$, as supplied by the diagonal
test. Then $C=\sqrt a\,\rho\sigma R_1[z^{3/2}]w$, so its square
condition holds with locally integrable $K/A$ since
$R_1[z^{3/2}]^2\le r_2$. The term $-\lambda R_1[z\log z]w$
in $G$ is dissipative by Jensen. For $b>0,h>0$,
$(b+h)\log(b+h)-b\log b\ge h\log h$ by superadditivity.
Hence the source bound holds with $\omega(h)=h\log(e/h)$
on $(0,1]$, extended by one above one and by zero at zero.
This concave modulus satisfies the required divergent integral.

The strip regularity and product integrability are not established
here for all weak solutions. In particular calibration alone gives
the first normalized moment, not $r_2$. This is a scale recovery
lemma, not a proof of unconditional nonlinear uniqueness. No Lean
verification is claimed.
