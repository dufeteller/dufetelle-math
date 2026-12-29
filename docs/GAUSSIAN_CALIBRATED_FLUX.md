# Gaussian smoothing of the calibrated principal fluxes

This estimate isolates a scalar error in the forward-equation
approach to [one Gaussian resolution](ONE_GAUSSIAN_RESOLUTION.md).
It does not assume the Fisher test of that note. Work at a fixed
date in its base variables, with conditional densities $f(l,z)$
of mass one in $z$. Assume bounded positive uniformly elliptic
$a,V,s$, uniformly spatially Lipschitz, and $|\rho|\le\rho_*<1$.
Here $a$ depends on price only, $s$ on the factor only, and
$\rho$ on time only. No derivative of $f$ or its conditional
moment is needed for the spatial estimate.

Write $n(l)=\int V(l,z)f(l,z)dz$, $v=aV/n$, and let $P_r$
denote Gaussian convolution of covariance $r^2 I_2$. Set
$$
 g=P_r f,\quad X=\partial_l\log g,\quad Y=\partial_z\log g,
 \quad I_r(l)=\int g(X^2+Y^2)dz .
$$
For the scalar Gaussian probability kernel $k_r$ let
$$
 m=k_r*n,\qquad
 O_r(l)=\frac1{r^2}\int k_r(h)(1+h^2/r^2)|n(l-h)-m(l)|^2dh .
$$
The claim is the slice inequality
$$
 \begin{aligned}
 \mathcal D_r(l)&=\int\left[
 X\partial_l P_r(v f)+2\rho Y\partial_l P_r(s\sqrt v f)
                    +Y\partial_z P_r(s^2 f)\right]dz\\
 &\ge c I_r(l)-K(1+O_r(l)).
 \end{aligned} \tag{1}
$$
Constants are uniform in $0<r\le1$. In particular the factor
density can be highly concentrated at scales smaller than $r$.

## 1. Freeze after differentiation

At the evaluation point use $\widehat v=a(l)V(l,z)/m(l)$.
For each pair $(A,\widehat A)$ equal to
$(v,\widehat v)$, $(s\sqrt v,s\sqrt{\widehat v})$, or $(s^2,s^2)$
and either coordinate $i$, define
$$
 E_i=\partial_i P_r(A f)-\widehat A\partial_i g .
$$
This is not the derivative of a product difference. Denote the
two-dimensional kernel by $K_r$ and the shift by $(h,j)=\xi$.
Cauchy–Schwarz against $K_r(\xi)f(l-h,z-j)d\xi$ gives
$$
 |E_i|^2/g\le\int K_r(\xi) f(l-h,z-j)
 \frac{\xi_i^2}{r^4}|A(l-h,z-j)-\widehat A(l,z)|^2d\xi .
$$
The squared difference is bounded by
$K(|\xi|^2+|n(l-h)-m(l)|^2)$, omitting the moment term for
$s^2$. Integrate first in $z$, using conditional normalization,
and then in $j$. Gaussian second and fourth moments give
$\int |E_i|^2/g\le K(1+O_r)$, or simply $K$ for $s^2$.

The frozen matrix has quadratic form
$\widehat v X^2+2\rho s\sqrt{\widehat v}XY+s^2Y^2$
bounded below by $(1-\rho_*)(\widehat v X^2+s^2Y^2)$.
Absorbing the three errors by Young proves (1).
One can also freeze at $aV/\int Vg$ since
$|\int V(l,z)g(l,z)dz-m(l)|\le Kr$ by Lipschitz continuity.
No spatial derivative of the frozen quantity is taken.

## 2. Equivalent scalar tests and a limitation

Writing $\operatorname{Var}_{k_b}n=(k_b*n^2)-(k_b*n)^2$,
$$
 |\partial_l m|^2\le r^{-2}\operatorname{Var}_{k_r} n
 \le O_r\le K r^{-2}\operatorname{Var}_{k_{2r}} n .
$$
For the last inequality dominate the polynomially weighted
kernel by $K k_{2r}$ and use Jensen to compare the two means.
In particular a spatial Lipschitz bound for $n$ suffices for
uniform error. More generally an absolutely continuous $n$ gives
$O_r\le K k_{2r}*|n'|^2$: bound the difference from $m$ via
$n(l)$ and Jensen, then use
$|n(l-h)-n(l)|^2\le |h|\int_0^{|h|}|n'(l-\operatorname{sgn}(h)y)|^2dy$.
The remaining kernel at $y\ge0$ is proportional to
$r^{-1}(3+y^2/r^2)\exp(-y^2/(2r^2))$.
This reduction alone cannot be used to absorb an arbitrary
multiple of the target Fisher information.

## 3. Precisely what the equation still has to pay

For classical solutions, in the notation of
[rectangle entropy](CONDITIONAL_RECTANGLE_ENTROPY.md), put
$B=q_l/q$, $C=q_u/q$, $F=v f$, $J=s\sqrt v f$ and let $b$
be the scaled factor drift. The conditional equation reads
$$
 2 f_u=F_{ll}+2\rho J_{lz}+(s^2 f)_{zz}+\mathcal R,\qquad
 \mathcal R=(2B+k)F_l+(B_l+B^2+kB)F-2Cf+
 2\rho B J_z-2(bf)_z .
$$
Hold $r$ fixed throughout the time test. With
$U_r=\partial_lP_r F$, $W_r=2\rho\partial_lP_r J+
\partial_zP_r(s^2f)$, the principal part is
$\partial_l U_r+\partial_z W_r$. For a smooth compact price
cutoff $\chi$ and positive reference $h$ of factor mass one,
write $L=\log(g/h)$, $H=\int gLdz$. Direct integration gives
$$
 \begin{aligned}
 2\frac d{du}\int\chi H\,dl+\int\chi\mathcal D_r\,dl
 ={}&\iint\chi L P_r\mathcal R-\iint\chi' L U_r\\
 &+\iint\chi(U_r\partial_l\log h+W_r\partial_z\log h)
 -2\iint\chi g\partial_u\log h .
 \end{aligned}
$$
All double integrals here use $dl\,dz$ with classical integrability
and vanishing boundary terms. The score terms on the second line
involving $U_r,W_r$ cost at most $\epsilon\int\chi I_r$ plus
$K_\epsilon\int\chi(1+O_r+\int g|\nabla\log h|^2dz)$ for
$\chi\ge0$, by Section 1. The remaining temporal, cutoff and
scalar terms must still be controlled together with initial
entropy. In particular one must not commute $B,C$ through $P_r$
without an estimate. Neither (1) nor the scalar oscillation test
alone proves the full regularized Fisher bound. No extension to
degenerate multipliers or Lean verification is claimed.
