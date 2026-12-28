# An integrated variance bound via exponential tilts of the price

[Normalized tilts](NORMALIZED_TILTS.md) give an estimate averaged over tilted laws for general (H).

## Scope and estimate

Here specialize the target to $a(t,x)=a_0(t)b(x)$ with positive
bounded factors bounded away from zero, measurable $a_0$ and $b$
of class $C^2$ with bounded first two derivatives. Take a single
calibrated law starting at price $x_0$, the bounded real-factor
coefficients of [first moment balance](WING_BALANCE.md), and
uniformly positive bounded $V$ with bounded time and first and
second spatial derivatives. Write
$$
 n=E[V\mid X=x],\qquad D=\frac{E[V^2\mid X=x]}{n}-n .
$$
For each fixed $a_*>0$ and all $R\ge a_*$, at sufficiently small $s$,
$$
 \int_s^{2s}\int_{R\le |x-x_0|\le 2R}D(t,x)\,dx\,dt
 \le C s^2(1+1/R).
$$
If the instantaneous covariation of $X$ and $V$ vanishes, the
right hand side improves to $Cs^2/R$. The latter includes autonomous
$V(y)$ at zero correlation. Neither bound uses regularity of
conditional moments, a score bound, or a spatial peak assumption.
This part uses only the calibrated weak law and the indicated
coefficient assumptions. It does not assert uniqueness by itself.

## An exponential test with a drift correction

Use time $u=\int_0^t a_0(v)dv$, price $z=\Phi(x)=\int_{x_0}^x
b(v)^{-1/2}dv$ and $A=V/n$. The price characteristics per unit
$u$ are variance $A$ and drift $AB(z)$ where
$$
 B(\Phi(x))=-\sqrt{b(x)}/2-b'(x)/(4\sqrt{b(x)}).
$$
Thus the calibrated marginal in these coordinates is that of
$dZ=B(Z)du+dW$, starting at zero. Put $F(z)=\int_0^z B(v)dv$,
$U=(B^2+B')/2$ and
$$
 T_\lambda=\exp(\lambda z-\lambda^2u/2-F(z)).
$$
The functions $B,B',U$ are bounded. By Girsanov from Brownian motion,
the likelihood is $\exp(F(W_u)-\int_0^u U(W_v)dv)$ by Itô's formula.
Therefore the marginal density times $T_\lambda$ lies between
$e^{\pm u\|U\|_\infty}$ times the Gaussian density
$g_u(z-\lambda u)$ of variance $u$. In particular $E T_\lambda$
is bounded uniformly in $\lambda$ on the finite horizon.

Let $f$ be the drift of $V$ and $G$ its covariation rate with $Z$
in the new time, both bounded. The derivative of $T_\lambda$ in
price is $(\lambda-B)T_\lambda$. The price generator applied to it,
including time derivative, gives
$T_\lambda((A-1)\lambda^2/2-AU)$. Applying the product rule and
conditioning in price gives exactly
$$
 \partial_u E[T_\lambda V]=
 \tfrac12\lambda^2 E[T_\lambda D]+
 E[T_\lambda(f-VAU+(\lambda-B)G)].
$$
Indeed $E[V(A-1)\mid Z]=D$. All tests are justified by localization
and bounded characteristics, which give finite exponential moments
of the price supremum for each fixed tilt. Uniformity in the tilt
is used only after taking expectations. No derivative of $n$ occurs.

## Integrating the tilts

Let $I_s$ denote the clock image of $[s,2s]$, so $c s\le u\le Cs$
there. Integrating between its endpoints, for nonzero $\lambda$,
$$
 \int_{I_s}\int g_u(z-\lambda u)D\,dzdu
 \le C(\lambda^{-2}+s/|\lambda|).
$$
The second term drops if $G=0$. On a price annulus in one direction,
$|z|$ is between two fixed multiples of $R$. Integrate the estimate
over tilts of that sign with $c_1R/s\le|\lambda|\le C_1R/s$,
choosing the constants to include
$[z/u-1/\sqrt u,z/u+1/\sqrt u]$ for every such $z,u$. This works
uniformly since $R\ge a_*$ and $s$ is sufficiently small.
The integral of the Gaussian kernel in $\lambda$ is at least
$c/u$ by substitution. The right side integrates to $C(s/R+s)$.
Tonelli, positivity and the bounded coordinate Jacobians now give
the asserted bound.

## Consequences for spikes and comparison

On each such annulus, for any $d>0$, the average over the time slab
of the Lebesgue length where $D>d$ is at most $Cs(1+1/R)/d$.
In the case $G=0$ summing over **all** dyadic annuli gives
$\int_s^{2s}\int_{|x-x_0|\ge a_*}D\le C_{a_*}s^2$.
These estimates control total length and do not claim a supremum.

For a conditional path theorem take also the assumptions of
[finite price moments](WING_MOMENTS.md) except its variance test.
Instead assume on either ray, for some $0<\nu<1$, that the
oscillation of $D(t,\cdot)$ over distances at most $t^\nu$
tends uniformly to zero as $t\downarrow0$. This involves only
the ratio $D$, not separate moduli of the two moments, time
derivatives or behavior at infinity of their gradients.
If the supremum in the moving annulus exceeds $2d$, at least
a length $s^\nu$ has $D>d$ in the region extended outward by
$s^\nu$. Sum the estimates over $O(1+|\log s|)$ annuli up to
$s^{-m}+s^\nu$ for the required cutoff exponent $m$. The
fraction of such times is at most
$C_d s^{1-\nu}(1+|\log s|)$, tending to zero. Boundedness gives
vanishing slab averages of the supremum there, hence the finite
moment criterion and equality of the original path laws.
When $G=0$ the same reasoning works on the whole ray directly.

The spatial modulus and the score and regularity assumptions for
the comparison step remain additional. This argument does not
extend the tilt estimate to arbitrary (H) or the six families.
