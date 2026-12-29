# Folded factor concentration with no branch mass lower bound

Keep the hypotheses of [median-window entrance](MEDIAN_WINDOW_ENTRANCE.md)
except for its conditional variance test. Suppose
$$
 V(t,x,y)=v(t,x,|y-y_0|)
$$
with the same uniform factor Hölder and bounded contrast assumptions.
Replace the variance under the price-time average by
$\operatorname{Var}(|Y_s-y_0|\mid X_s=l)$. Then the full joint
path laws still agree. No symmetry of the factor drift, volatility,
correlation or conditional distributions is imposed. In particular
the proof never replaces the signed factor SDE by a reflected SDE.

## 1. Reconstruct a radius, keeping the original densities

Write $f$ for the conditional density in $z=(y-y_0)/\sqrt t$.
The [dyadic reconstruction](TIME_WINDOW_FISHER_ENTRANCE.md) uses
the original joint weak equation and original Fisher test. It gives
the uniform $L^4$ bound, translation and scaled-price $L^1$ moduli
of exponent $\nu=19/100$ and the adjacent-date comparisons before
using any centered moment. Use the good points selected in the
median proof with the new variance. Pushing the comparison forward
by $z\mapsto |z|$ contracts total variation. Thus the very same
median tail argument gives, with $a=\int |z|f(z)dz$,
$$
 \int ||z|-a|^{7/4} f(z)dz\le C .
$$
Two nearby prices have folded laws close in total variation.
The interval overlap and chaining argument for their radius means,
followed by averaging against the price law and the unconditional
first factor moment, gives $a\le C R$, $R=1+|x-x_0|/\sqrt t$.

Set $p=9/8$, $d_a(z)=||z|-a|$ and $W_a=(1+d_a^2)^{p/2}$.
The $L^4$ and folded moment bounds imply
$$
 \int_{d_a>M} W_a f^2\le C M^{-1/24}\quad(M\ge1)
$$
by the same Hölder exponents $2/3,1/3$ as in the median proof.
This bound involves the distance to the **union** of two centers,
so neither branch needs positive mass. It gives the entrance
polynomial bound with weight $(1+z^2)^{p/2}$ and growth $C R^p$
by $|z|\le a+d_a(z)$.

## 2. The improved clock sees only the folded radius

Choose $0<\alpha'<\min(\alpha,1/16)$. At a fixed price, subtract
$v(t,x,\sqrt t\,a)$ in the covariance of $V$ with any bounded
factor test. Its absolute value for tests bounded by one is at most
$C t^{\alpha'/2}$ by the folded moment. No other term in the
[normalized clock calculation](CONDITIONAL_FISHER_CLOCK.md) needs
the signed centered moment. With price doubling and spatial modulus
$\nu$, the improved clock is therefore
$L=R^{2-\nu}+t^{\alpha'/2}R^2$ as before (equivalently use the
smooth comparable $R=\sqrt{1+(x-x_0)^2/t}$).

For clarity, consider neighboring profiles in the **base** coordinate
$z$ over the backward time window of length $\epsilon t/L$ and price
radius $\epsilon\sqrt t$. Their differences from the base tend
uniformly to zero against tests with two bounded derivatives and
bounded function norm at most one, by the clock calculation.
The radius means in base units differ by a bounded constant:
use the sum of two smooth cutoff bumps around $\pm a$ covering
the base mass up to a small fixed error (use one minus the product
of the two complementary cutoffs). The neighboring law then gives
the union positive mass, and its folded moment forces the bound.
In particular its weighted tail estimate holds with $d_a$ as well.

To upgrade weak comparison to $L^2(W_a dz)$, first restrict to
$d_a\le M$. Convolve both densities in $z$ with a smooth kernel
of radius $\delta$. The translation modulus and interpolation with
$L^4$ make the unweighted $L^2$ smoothing error uniformly small.
For fixed $\delta$ the smoothed difference tends uniformly to zero
by the weak test estimate applied to all translates of the kernel.
The restricted set has length at most $4M$ and bounded weight,
independent of the peak separation. Take $M$ large first using the
tail bound, then $\delta$ small, then the parameter window small.
This avoids requiring either peak to stay in a fixed compact set.

## 3. A common floor for two moving centers

Use the averaging construction of the clock proof on the actual
signed-factor densities. Replace the reference floor inside the
average by the equal mixture of the two scaled probability floors
with profile $g(z)=c(1+z^2)^{-p/2}$ and physical centers
$y_0\pm\pi_{u,l}(|y-y_0|)$ at the integration parameters $(u,l)$.
In base coordinates this mixture is comparable to $1/W_a$,
uniformly even for coincident centers, by the bounded radius shift.
The compact factor kernel applied to the averaged density and its
scaled kernel derivatives decays at least as $(1+d_a)^{-7/4}$
by the folded moment. The weighted approximation and derivative
estimates therefore go through unchanged: for any required small
chi-square tolerance the constructed probability density $r$ has
$t|\nabla\log r|^2\le C$ and $t|\partial_t\log r|\le CL$.
The centers are never differentiated. Their polynomial growth
gives the required polynomial bound for $1/r$.

The median proof's central cutoff with $p=9/8$ and its critical
closure give joint equality and the original signed-state cylinder
restart gives trajectory equality. This is a sufficient theorem
for a subclass. It is not a general reduction to the variance of
$V$ itself. For example the equal mixture of two unit-variance
normal profiles centered at $\pm a$ has signed variance $1+a^2$
but folded variance at most one, by $||a+G|-a|\le |G|$ for a
standard normal $G$. This illustrates the difference of the tests
without asserting these profiles solve the calibrated equation.
The Fisher-window assumption remains. No Lean verification is claimed.
