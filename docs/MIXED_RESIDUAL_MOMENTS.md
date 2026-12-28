# Separate factor and price exponents for the reference residual

## Gaussian diagnostic

Even for independent Brownian factor and unit-variance log price
started at zero, the scaled residual of
[the integrated test](INTEGRATED_FLUX_MOMENT.md) is
$B=t\mathcal B=y_{\rm fac}^2/t-1$. Indeed the conditional price
score vanishes and the factor score is $-y_{\rm fac}/t$.
Thus $R(e^{\eta B})=e^{-\eta}/\sqrt{1-2\eta}$ for $0<\eta<1/2$
and the expectation is infinite for $\eta\ge1/2$. Requiring a
large exponent on the whole joint law can miss this basic profile.

## Conditional result

Keep the framework and flux identity of the integrated test.
Replace its exponential hypothesis by
$$
 M(t,x)=1+R(e^{\eta B}),\qquad
 \operatorname{ess\,sup}_{0<t<t_*}\int q M^p\,dx<\infty .
 \tag{1}
$$
Here $\eta>0$ is **arbitrary**, fixed first. A sufficiently large
finite $p$ depending on $\eta$ and the structural constants suffices.
In particular $\log M\le f(|x-x_0|/\sqrt t)$ for locally bounded
$f(u)=o(u^2)$ suffices. Then the one-time and trajectory laws agree
in the retained comparison class.

## Why the two exponents can be separated

Use $w=y_{\rm fac}/\sqrt t$ and let $\rho$ be the density of $R$
in this coordinate. The localization and tiling of the integrated
test apply for fixed $\eta$ with constants depending on $\eta$.
Explicitly take $G=1+\log M+\log^-\rho$. The cutoff Jensen
bound there now has factor $1/\eta$ and Young's inequality costs
$C_\eta h^3$, bounded by $C_\eta/h$ for $h\le1$. Thus
$\int_{z-h}^{z+h}S\,dw\le C_\eta(1/h+hG(z))$.
Taking $h=G(z)^{-1/2}$ and choosing the tiling fraction small
depending on $\eta$ gives
$$
 (P+R)(S)\le C_\eta(P+R)(G)+\ell I_P/2
$$
with $\ell$ small enough for Fisher absorption. The constants so
far do not depend on $p$.

The crucial price function is $D=\log R(e^{(\log^-\rho)/2})$.
It has **every finite exponential moment under price**, uniformly
at small times. Indeed let $d_t$ be distance to the nearest scaled
starting label. Then
$$
 e^D\le1+\int\sqrt\rho\,dw
 \le 1+\left(\int(1+d_t^2)^{-1}dw\right)^{1/2}
             R(1+d_t^2)^{1/2}.
$$
The first integral is bounded by $\pi$ times the number of labels.
Conditional Jensen and the bounded displacement moments give the
claim, with constants allowed to depend on the order.

For $F=\mathrm{KL}(P\Vert R)$, entropy transfer for the log-density
term alone yields
$$
 (P+R)(G)\le 2+2\log M+2F+4D .
$$
Consequently $t|n_x|^2\le C_\eta(1+\log M+D)$ by the reference
bound alone. The local regularity and forward argument of the
integrated test give $y=1+\log(1/E)\ge c t^{-1/13}$ if entropy
is positive somewhere. Put $W=\log M+D$. Cauchy-Schwarz gives
$N_p=\operatorname{ess\,sup}_t\int q e^{pW/2}<\infty$ near zero.
Jensen under $qH^2/E$ completed at zero gives
$$
 \int q H^2 W\le (2E/p)\log(1+2N_p/E).
$$
Since $H^2 F\le2F$, the absorbed comparison yields
$$
 -y'\le C_{\eta,p,N_p}/t+C_\eta y/(pt)
             +C b(t)(1+t^{1/4}y^{1/4}).
$$
Divide by $y$ and integrate backwards as in the integrated test.
Taking $p>13C_\eta$ rules out positive entropy. There is no lower
threshold on $\eta$ and no requirement of uniform moment sizes
as $p$ grows. The retained strip argument identifies path laws.

## A nonconstant calibrated example with explicit reference law

On $0\le t\le T$ take $x_0=y_0=0$, target $a=1$, unit factor
diffusion and zero correlation. Choose a nonzero smooth compactly
supported function $\psi$ on the price line, put
$f(y)=y e^{-y^2/2}$ and take
$$
 V=1+\varepsilon t^2\psi(x)f(y),
 \qquad 0<|\varepsilon| T^2\|\psi\|_\infty\|f\|_\infty<1.
$$
Write $q_t$ for the normal density with mean $-t/2$ and variance
$t$, and $g_t$ for the centered normal density of variance $t$.
Prescribe the factor drift
$$
 b(t,x,y)=-\frac{\varepsilon t}{2(1+t)}e^{-y^2/2}
 \left[t^2\psi''(x)-2tx\psi'(x)
                  +(x^2-t-t^2/4)\psi(x)\right].
$$
The coefficients are bounded and uniformly spatially Lipschitz.
The reference is $r=q_t g_t$, with conditional mean of $V$ equal
to one by oddness. To verify the forward equation note
$$
 \partial_y[-t e^{-y^2/2}g_t/(1+t)]=f g_t,\qquad
 t^2(\partial_{xx}+\partial_x)(q_t\psi)/q_t
 =t^2\psi''-2tx\psi'+(x^2-t-t^2/4)\psi .
$$
Thus the additional price flux
$\varepsilon t^2 f g_t(\partial_{xx}+\partial_x)(q_t\psi)/2$
equals $\partial_y(br)$ and cancels in the joint equation.
The product densities tend weakly to the point start. For the
linear equation with mean fixed at one, smooth bounded coefficients
with bounded spatial derivatives and uniform ellipticity give
uniqueness by backward Kolmogorov duality. Hence the diffusion
with this fixed mean realizes the product marginals and is calibrated.
This does not assert independence of the two coordinate paths.

Here $U=(0,-y/t)$ and $CU=(0,-y/t)$, so the diagnostic formula
for $B$ holds unchanged despite the nonconstant multiplier.
Condition (1) holds for every $p$ at any fixed $0<\eta<1/2$.
This verifies the residual test for a genuine calibrated reference.
Uniqueness by the comparison above still requires the retained
competitor hypotheses. The example is not a verification of the
six families or a deduction of (1) from (H), (L), (C).
This calculation is analytical without Lean certification.

[Negative Sobolev comparison](NEGATIVE_SOBOLEV_COMPARISON.md) removes all competitor regularity assumptions for this example and a larger class.
