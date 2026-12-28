# Gaussian lower bound from the reference score

[Conditional tails](CONDITIONAL_TAIL.md) give an alternative multiplier hypothesis under a second moment bound on the logarithmic score integral.

## Strengthened conditional comparison

In [reference transfer](REFERENCE_TRANSFER.md) remove the assumed
Gaussian lower bound everywhere, including at the trace step. Keep
the conditional concentration of $V$ and all other assumptions, but
replace the uniform joint score bound by the following weaker one:
$$
 M(t)=\iint r\exp(\lambda t|\nabla\log r|^2),\quad
 h(t)=\log M(t),\qquad
 \sup_{0<s\le T/2}\frac1s\int_s^{2s} h(t)\,dt<\infty .
$$
Here $M\ge1$. The original path laws still coincide. The proof uses
a spatial lower estimate followed by a time selection argument.
This does not show exponential score integrability under (H), (L),
(C), nor does it remove the conditional concentration test.

## A spatial estimate with logarithmic dependence on the score integral

Fix a time with finite $M$. Set
$g(z,w)=t\,r(t,x_0+\sqrt t\,z,\sqrt t\,w)$.
Then $\int g=1$ and $\int g e^{\lambda|\nabla\log g|^2}=M$.
Put
$$
 u=\sqrt{1+h+(-\log g)_+}.
$$
The strip assumptions ensure local Lipschitz continuity. Almost
everywhere on the set $|\nabla u|^2\ge1/(2\lambda)$ we have
$g<1$, $|\nabla\log g|^2=4u^2|\nabla u|^2$, hence
$$
 \log g+\lambda|\nabla\log g|^2-h
 =1-u^2+4\lambda u^2|\nabla u|^2
 \ge 2\lambda|\nabla u|^2 .
$$
Thus on this set $|\nabla u|^4\le C_\lambda g e^{\lambda|\nabla\log g|^2}/M$.
On its complement the gradient is bounded. In every ball of radius
two the fourth power has integral bounded independently of $M,t$
and the ball center.

For completeness, on any unit disk $B$, for $x\in B$, average the
segment estimate for $|u(x)-u(y)|$ over $y\in B$. Polar integration
around $x$ and reversal of radial integrals give
$$
 |u(x)-u_B|\le C\int_B\frac{|\nabla u(v)|}{|x-v|}dv\le C_\lambda .
$$
The last step uses Hölder with exponents $4,4/3$ in dimension two.
Local Lipschitz continuity justifies the segment argument on almost
every ray. Chaining overlapping disks gives
$u(x)\le u(x')+C_\lambda(1+|x-x'|)$ for any scaled points.

For every initial label, bounded drift and variance rates place at
least half its conditional mass in a fixed-radius disk around
$(0,y_i/\sqrt t)$ by the second moment bound. The full density
somewhere in that disk is at least $\pi_i$ divided by twice the
disk area. The minimum over finitely many labels is positive.
Using this point for $x'$ gives $u(x')^2\le C+h$ and therefore
$$
 r(t,x,y)\ge t^{-1}\exp\left[-C\left(1+h(t)+
 \frac{|x-x_0|^2+\min_i|y-y_i|^2}{t}\right)\right].
$$
In particular the uniform score assumption of the earlier theorem
already implies its lower bound.

## Recovering the trace without a uniform bound

On every slab $s<t<2s$ at least half the times satisfy
$h(t)\le 2(1+\sup_s \operatorname{avg}_{[s,2s]}h)$.
The [mixed trace](MIXED_TRACE.md) gives vanishing slab average of
the spatial $L^1$ difference of the densities. Indeed the clock with
$\epsilon=\sqrt s$ has comparable time Jacobian and its slab lies
in a fixed compact positive clock interval. Translate the label
charts back and sum. On just the good times above the scaled lower
bound has uniform constants. The absolute log truncation from
[price comparison](PRICE_CURRENT.md) applies on that subset:
the scaled competitor has bounded slab $L^{3/2}$ norm, the centered
fourth moments are bounded, and the negative log ratio squared
against the competitor is dominated in integral by a constant times
the reference mass. Thus the average entropy over the good subset
tends to zero. This supplies a sequence tending to zero with $E\to0$.

## Propagation through the exceptional times

Retain $F,J,N$ of reference transfer. Its conditional estimates are
unchanged, with $\int qe^J=eM(t)$. On a slab scale both coordinates
by $\sqrt s$ and let $P_s(t)=\int\hat p(t)^{3/2}$ in scaled space.
The occupation bound gives a uniformly bounded time average of $P_s$.
The new lower bound and spatial Cauchy-Schwarz at fixed time give
for small fixed $\eta>0$
$$
 N(t)\le C e^{C\eta h(t)}(1+P_s(t))^{1/2}.
$$
Indeed the remaining exponential squared displacement moment is
uniformly bounded after choosing $\eta$ small, and
$\int\hat p^{1+2\eta}\le1+P_s$ for $\eta\le1/4$.
Consequently $\log(1+N)$ has bounded slab averages even though
$N$ need not. For $2\epsilon<\min(1,\eta)$ use Cauchy-Schwarz
to obtain
$$
 \int q F e^{\epsilon(J+F)}\le C\sqrt{M(t)N(t)}.
$$
Jensen under $qF/E$ now yields for positive entropy
$$
 \int q F(J+F)\le C E(1+h+\log(1+N)+\log_+(1/E)).
$$
The multiplier $t^{2\alpha-1}(1+h+\log(1+N))$ is integrable
by dyadic summation since $\alpha>0$. Osgood from the selected
trace sequence gives zero entropy at every positive date, and
the positive-strip path argument gives the conclusion.

The Lean additions concern the scalar gradient estimate and the
conversion of growth of the transformed log into a lower bound.
They do not certify the spatial integration or the path theorem.
