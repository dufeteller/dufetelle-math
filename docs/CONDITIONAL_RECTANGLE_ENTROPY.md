# A conditional entropy inequality for the shrinking rectangles

This is a sufficient test for (1) of
[shrinking rectangles](SHRINKING_FISHER_RECTANGLES.md) in a more
regular subclass. It uses the joint forward equation. In particular,
no second derivative of the price density occurs in the estimate.
It does not establish the test from the existence assumptions.

## 1. Conditional equation in base units

Use the bounded elliptic autonomous-factor setup of the parent
argument. Around a terminal point $(t,x)$ use time units $t$,
price units $\sqrt t$ centered at $x$, and factor units $\sqrt t$
centered at $y_0$. Denote the new variables by $u,l,z$, the
scaled price density by $q$, the conditional density by $f$,
the target by $a$, the factor diffusion by $s$ and its scaled
drift by $b$. Write $k=\sqrt t$, so the price drift is $-kv/2$.
Assume positive classical densities and enough decay for the
integrations below (for instance Gaussian upper tails for $f$
locally uniformly in time and price, with polynomial bounds on
logarithms and derivatives through the orders used). Assume bounded
first spatial derivatives of $a,V,s$ uniformly in these units.
For a classical calculation coefficients may be taken smooth,
with no uniform higher derivative bounds needed. Put
$$
 B=q_l/q,\quad n=\int Vf,\quad v=aV/n,\quad F=vf,\quad
 D=F-af,\quad J=s\sqrt v f .
$$
All unspecified inner integrals are in $z$. Subtract the scalar
equation times $f$ from the joint equation and divide by $q$:
$$
\begin{aligned}
 2f_u={}&\partial_l[a f_l+D_l+(k+B)D]
 +(a_l+ka+2Ba)f_l+B D_l+(B^2+kB)D\\
 &+2\rho\partial_z(J_l+BJ)
 +\partial_z[(s^2 f)_z-2bf].
\end{aligned}
$$
Indeed the residual second price derivative contributes
$q^{-1}(qD)_{ll}=D_{ll}+2BD_l+(B_l+B^2)D$.
The divergence retains the entire $B_l$ term.

## 2. The dissipation and correlation

Let $h(z)$ be any fixed positive smooth probability density for
this rectangle with the indicated integrals finite and polynomially
bounded log and log derivative. Define
$$
 L=\log(f/h),\quad H=\int fL,\quad U=\int f L^2,\quad
 G=\int f|(\log h)'|^2,\quad W=\int f(v-a)^2,\quad
 I=\int f(X^2+Y^2),\quad X=f_l/f,\quad Y=f_z/f .
$$
Use $\mu=\int FX/a$ and $Z=X-\mu$. The normalization gives
$n_l/n=\mu+\int V_l f/n$, hence
$$
 a f_l+D_l=F_l-a_l f=FZ+O(f),\qquad
 J_l=J(Z+\mu/2)+O(f).
$$
All constants depend only on the fixed coefficient bounds and
horizon. Since $\int FZ=0$ and $\int fX=0$,
$\int FZX=\int FZ^2\ge c\int fX^2$.
The leading form after testing by $L$ is
$$
 \int f(vZ^2+2\rho s\sqrt v ZY+s^2Y^2)\ge c I
$$
by the correlation gap. The remaining term proportional to
$\mu\int JY$ costs only $C\sqrt I$ since
$\int JY=-\int(s\sqrt v)_z f$ and $|\mu|\le C\sqrt I$.
Terms containing the reference score from $J_l$ or the factor
flux cost $C(1+\sqrt I)(1+\sqrt G)$.
For the term $B\partial_z J$ use the undifferentiated test $L$:
$|\int L J_z|\le C\sqrt U(1+\sqrt I)$.

## 3. Local inequality

For a compact smooth price cutoff $\chi$, testing by $\chi^2 L$
and integrating gives
$$
 \frac{d}{du}\int\chi^2 H\,dl+c\int\chi^2 I\,dl
 \le C\int\left[\chi^2\{1+G+(1+B^2)(U+W)\}
                  +|\chi'|^2 U\right]dl . \tag{2}
$$
Here are the remaining estimates. The flux $(k+B)D$ against $X$
costs $C(1+|B|)\sqrt{WI}$. The cutoff derivative costs at most
$C|\chi\chi'|\sqrt U(1+\sqrt I+(1+|B|)\sqrt W)$.
The two first-order nondivergence terms cost
$C\chi^2(1+|B|)\sqrt U(1+\sqrt I)$ using
$\|D_l/\sqrt f\|_2\le C(1+\sqrt I)$. The last price term
costs $C\chi^2(1+B^2)\sqrt{UW}$. Apply Young's inequality
with sufficiently small total dissipation loss. The entropy
derivative uses $\int f_u=0$ and the independence of $h$ from
time. Thus (2) contains neither a derivative of the conditional
mean nor a derivative of the scalar score on its right side.

## 4. A sufficient test involving only profile values and scalar data

Use exponent $\alpha$ for the parent's price scale exponent,
$2\delta<\alpha<1/2$, and put $w=\tau^\alpha$,
$d=\tau/R^2$. Take $\chi=1$ on $|l|\le4w$, supported in
$|l|\le8w$ with derivative bounded by $C/w$.
Denote by brackets spatial averaging over this larger interval,
and by a bar averaging in $u$ over $[1-d,1]$. Suppose for each
rectangle a single $h$ can be chosen so that
$$
 [H(1-d)]\le C d\,\tau^{-\delta}/w,\qquad
 \overline{[1+G+(1+B^2)(U+W)+w^{-2}U]}
 \le C\tau^{-\delta}/w. \tag{3}
$$
Integrate (2), discard the nonnegative final entropy and divide
by $d$. The result is an upper bound $C\tau^{-\delta}$ for the
time average of the inner spatial integral of $I$. Since
$I=4\int|\nabla\sqrt f|^2$, changing back to physical variables
gives exactly the parent rectangle bound. With all its other
hypotheses this yields the same one-date conclusion and then the
separate path-law conclusion. Only one candidate needs this test.

The price score multiplies the dispersion $W$ even when $U$ is
small. In particular for a Gaussian price law $B$ can be of order
$R$ at the center. At a fixed coarse scale (3) can then demand
very small dispersion in the wings. The criterion is an alternative
sufficient condition and can be stronger than the original Fisher
bound. Neither the weak entropy chain rule for arbitrary existence
solutions nor the uniform estimates (3) are claimed here.
No Lean check is claimed.
