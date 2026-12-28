# Automatic scalar cancellation for separable Lipschitz targets

## Result

Suppose near zero $a(t,x)=\alpha(t)\sigma(x)^2$, with $\alpha$
measurable, $\sigma$ Lipschitz, both bounded above and separated
from zero. There is no bounded second derivative assumption.
Let $q$ denote the scalar log price density from $x_0$ and set
$$
 u=\int_0^t\alpha(r)\,dr,\qquad
 z(x)=\int_{x_0}^x\frac{dw}{\sigma(w)},\qquad
 G=-\frac{z(x)}{u\sigma(x)},\qquad F=1+\partial_x\log(aq).
$$
For small times, with constants independent of price,
$$
 |F-G|\le C(1+\sqrt u\,|G|),\qquad
 G_x\ge-\tfrac12 G^2-C/t . \tag{1}
$$
The first bound is for the weak score almost everywhere.
Under the other bounded-model hypotheses of
[marginal cancellation](PRICE_SCORE_CANCEL.md) this removes its
additional scalar time derivative assumption near zero.
The target can revert to (H) on later strips where the retained
positive-strip comparison holds. This is a result for a subclass
of (H), not for arbitrary time dependence of the spatial shape.

## A bounded drift bridge estimate

First take smooth spatial coefficients with bounded derivatives,
keeping all estimates uniform in derivatives above first order.
In the clock $u$ the Lamperti variable has unit diffusion and
drift $b(z(x))=-(\sigma(x)+\sigma'(x))/2$. Write $B'=b$,
$B(0)=0$, $p(u,z)$ for the density from zero, and $g_u$ for
the centered Gaussian with variance $u$. We claim
$$
 p(u,z)=e^{B(z)}g_u(z)(1+O(\sqrt u))
 \tag{2}
$$
uniformly even as $|z|\to\infty$. Only $\|b\|_\infty$ enters
the error. Girsanov and Itô express the ratio as the Brownian
bridge expectation of
$\exp(-\tfrac12\int_0^u(b'+b^2)(X_s)\,ds)$ from zero to $z$.

To bound the signed derivative integral, put $v=z/u$ and solve
$J'/2+vJ=b$. For $v>0$ take
$J(x)=2\int_{-\infty}^x e^{-2v(x-y)}b(y)\,dy$.
For $v<0$ take the negative of the integral with limits $x$
to infinity and the same integrand. For $v=0$ take a primitive
of $2b$. Thus $|J'|\le4\|b\|_\infty$ in all cases and
$J''/2+vJ'=b'$. The bridge has drift
$v-(X_s-vs)/(u-s)$, so
$$
 \int_0^u b'(X_s)ds=J(z)-J(0)-\int_0^u J'(X_s)dW_s
       +\int_0^u J'(X_s)\frac{X_s-vs}{u-s}ds .
$$
The martingale has quadratic variation at most $C u$.
The absolute last term divided by $\sqrt u$ has bounded
exponential moments of each fixed order. Indeed the standard
deviation of $X_s-vs$ is $\sqrt{s(u-s)/u}$, and the integral
of this standard deviation divided by $u-s$ is $C\sqrt u$.
Use Jensen with these normalized weights and the absolute
standard normal law. This also justifies the endpoint limit.

The deterministic endpoint term requires separate treatment.
For $v\ne0$, $|J(z)-J(0)|\le 2\|b\|_\infty/|v|$ by the
integral formula, and also $\le4\|b\|_\infty |z|$. Their minimum
is $O(\sqrt u)$ because $|z|=u|v|$. For $v=0$ the difference
vanishes. Thus the bridge exponent has second moment $O(u)$ and
bounded exponential moment of twice its absolute value. Applying
$|e^s-1|\le |s|e^{|s|}$ proves (2).

## From density to score

Set $H=e^{-2B}p$. The forward equation becomes
$H_u=H_{zz}/2+b H_z$ with no potential term.
At $(u,z)$ put
$r=c/ (u^{-1/2}+|z|/u)$ for a small fixed $c>0$.
On $[u-r^2,u]\times[z-r,z+r]$ the Gaussian is comparable to
$g_u(z)$ by its formula. Subtract the caloric function
$P(s,y)=e^{-B(z)}g_s(y)$. By (2) and the Lipschitz bound for $B$,
$$
 \sup|H-P|\le C\sqrt u\,P(u,z),\qquad
 \sup |b P_y|\le C P(u,z)/r .
$$
The difference solves the bounded drift heat equation with
forcing $bP_y$. The interior spatial gradient estimate gives
$$
 |H_z-P_y|(u,z)\le C(r^{-1}\sup|H-P|+r\sup|bP_y|).
$$
For clarity this estimate follows by scaling to unit radius.
On nested cylinders of radii $1/2\le l<L\le1$ localize the
difference by a cutoff with first spatial derivative $O(1/(L-l))$
and time and second spatial derivatives $O(1/(L-l)^2)$.
The heat kernel gradient has spatial integral $C/\sqrt s$.
Using it on the last $\epsilon^2(L-l)^2$ units, including the
initial convolution term, bounds the inner gradient supremum by
$C_\epsilon(\sup|H-P|+\sup|\text{scaled forcing}|)/(L-l)$
in scaled variables plus $C\epsilon$ times the outer gradient
supremum. Take $C\epsilon<1/4$ and iterate with geometrically
halved gaps. This uses no derivative of the drift.

Dividing by $H$ and using (2) gives
$|\partial_z\log H+z/u|\le C(1+\sqrt u\,|z|/u)$.
Since $q=p/\sigma$ and
$2B(z(x))=-(x-x_0)-\log(\sigma(x)/\sigma(x_0))$,
the exact cancellation is $F=(\partial_z\log H)/\sigma$.
The second inequality in (1) follows by differentiating $G$
and using Young on the term bounded by $C|G|$.

For Lipschitz $\sigma$ use smooth mollifications preserving the
bounds. Their scalar processes converge by the uniform Lipschitz
SDE estimate. On each compact price interval at each fixed small
positive time (2) gives uniform upper and positive lower density
bounds, and (1) gives spatial equicontinuity of the densities.
Weak convergence therefore identifies the locally uniform limit.
Pass the two signed derivative inequalities for $\log(aq)$
against nonnegative smooth tests, using uniform convergence
of the coordinate maps and $G$. This proves (1) without
differentiating a nonsmooth drift.

## Entropy absorption

In [the weak spatial proof](WEAK_PRICE_TEST.md) use the same
notation $V_*=\int qG^2\Phi$, $W_*=\int q(F-G)^2\Phi$.
Instead of its local remainder assumption, (1) gives directly
$W_*\le C E+C u V_*$. For small enough time this absorbs any
fixed multiple of $W_*$ into the favorable term in that proof.
The derivative inequality has $b(t)=C/t$, whose backward
integral is logarithmic. Thus the previously stated contradiction
applies without a separate assumption on $q_t$. The conditional
reference score, trace framework and bounded joint model
hypotheses are still needed.

This argument is analytical and has not been checked in Lean.

## A second consequence without the conditional score test of marginal cancellation

Formula (2) also gives the stronger Mills bound needed in
[case 2 of ray duration](RAY_DURATION.md). On either ray write
$x$ now for outward displacement. For $x\ge a_*>0$ and $h\ge0$
the bi-Lipschitz coordinate and the Lipschitz primitive imply
$$
 q(t,x+h)/q(t,x)\le C\exp(Ch-cxh/t).
$$
The bounded Jacobian ratio costs a constant. Integration gives
$Q(t,x)\le C_{a_*}tq(t,x)/(1+x)$ for small times. Consequently
that alternative comparison applies under its own assumptions,
including the joint score bound and mean gradient requirement,
without differentiability of $\sigma$ beyond Lipschitz continuity.

[Switching profiles](SWITCHING_PRICE.md) allow infinitely many spatial profile changes at the initial date using a conditional variance in the score calculation.
