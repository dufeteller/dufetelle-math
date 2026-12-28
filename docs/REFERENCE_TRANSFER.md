# A reference-only replacement for the conditional score test

[The spatial score estimate](SCORE_LOWER.md) derives the lower bound and weakens uniform score control to logarithmic time averages.

## Statement

Use [signed mixed comparison](SIGNED_MIXED.md), dropping its $K$
condition. Keep the model, finite initial support, positive-strip
regularity of both laws, and trace hypotheses there. Require the
Gaussian lower bound on $r$ on the whole horizon, allowing constants
depending on $T$. In the notation of [ordinary entropy](ORTHOGONAL_PRICE.md)
assume for some $0<\alpha\le1/2$, $\lambda>0$, $C<\infty$,
$$
 \int R\exp(\lambda |V-n|^2/t^{2\alpha})dy\le C,\qquad
 \iint r\exp(\lambda t|\nabla\log r|^2)dxdy\le C.
$$
The first test is conditional, uniformly in price. The second is
a joint integral, uniformly in time. Both concern only the reference.
Then the original trajectory laws agree. No conditional score bound
under the competitor is required. These are additional assumptions,
especially the concentration of the reference multiplier. They are
not established for arbitrary dispersed initial levels.

## Conditional transfers

Write $F=\int P\log(P/R)dy$, $E=\int qFdx$,
$S=\sqrt t\,\nabla\log r$, $W=(V-n)/t^\alpha$ and
$J=1+\log\int R\exp(\lambda|S|^2)dy$. Then $\int qe^Jdx\le eC$.
For any scalar $g$, Jensen gives
$P(g)\le F+\log R(e^g)$, writing densities as expectations.
In particular
$$
 P(W^2)\le C(1+F),\qquad P(|S|^2)\le C(J+F).
$$
For each component $S_j$ we have
$$
 |(P-R)W|\le C\sqrt F,\quad
 |(P-R)S_j|\le C\sqrt{F(J+F)},\quad
 |(P-R)(WS_j)|\le C\sqrt{F(J+F)} .
$$
For $F\ge1$ this follows by Cauchy-Schwarz and the preceding
moment bounds for both laws. For $F\le1$, under $R$ the variables
$W,S_j/\sqrt J$ have uniformly bounded exponential square moments
by concavity of the power $1/J$. Their product has a uniformly
bounded exponential absolute moment by Young. For each of these
three normalized variables $g$, Taylor's formula then gives
$\log R\exp(s(g-Rg))\le C s^2$ for uniformly small $|s|$.
Apply Jensen to both signs with $s=c\sqrt F$ and use equality of
the laws if $F=0$. In particular the product estimate for small
entropy costs $\sqrt J$, not $J$.

## Revisit the errors before squaring

Let $M=t^{\alpha-1/2}\sqrt{F(J+F)}$. Constants may depend on $T$.
Then $|m-n|\le Ct^\alpha\sqrt F$ and
$|q_x/q|+|n_x|\le C(1+\sqrt{J/t})$ by the reference moment bounds.
In the mean derivative formula of ordinary entropy,
$$
 (P-R)((V-m)F_x)
 =t^{\alpha-1/2}(P-R)(WS_x)+(n-m)(P-R)F_x
$$
where $S_x$ denotes the price component. The first term costs
$CM$. In the second use $|(P-R)F_x|\le C\sqrt{(J+F)/t}$
from the raw second moments. The $V_x$ term costs $C\sqrt F$
by Hellinger. Thus $\delta_x=(n/m)B+O(M)$ in the notation of
signed mixed comparison. All terms multiplied by $\gamma$ or
$\delta$ there have coefficients of conditional $L^2(P)$ norm
at most $CM$, by $|\gamma|+|\delta|\le Ct^\alpha\sqrt F$ and
the raw score bounds, including the derivative of $n$.

For the remaining scalar $B\langle U\rangle$, centering gives
$|B|\le Ct^\alpha\sqrt{1+F}\,D$ by $P(W^2)$ and
$\langle U\rangle=-(P-R)F_x$. For $F\le1$ use the small-entropy
transfer for $S_x$, and for $F\ge1$ the raw second moment.
In either case $|B\langle U\rangle|\le CMD$.
As before $|B|\le CD$ separately by bounded contrast. The signed
quadratic form and Young therefore give
$$
 2E'\le C t^{2\alpha-1}\int q F(J+F)dx .
$$

## Exponential tail of the conditional entropy

For sufficiently small $\eta>0$ put $N(t)=\int q e^{\eta F}dx$.
We claim $\int_0^T t^{2\alpha-1} N(t)dt<\infty$.
By Jensen, $N(t)\le\iint p(p/r)^\eta$. On $s<t<2s$ rescale
both spatial coordinates by $\sqrt s$ and time by $s$, translating
price by $x_0$. Write $\hat p,\hat r$ for the scaled densities
and $L$ for distance to the nearest scaled starting site.
Then $\hat r\ge c\exp(-C(1+L^2))$ and
$\int\hat p\exp(c' L^2)$ is uniformly bounded for small $c'>0$
by bounded drifts and variance rates, conditioning on the label.
The [central Fisher occupation estimate](CENTRAL_FISHER.md)
gives a uniform slab integral of $\hat p^{3/2}$ by mixing the
translated label densities. Thus Cauchy-Schwarz under the scaled
space-time probability bounds the slab average of $N$ by
$$
 C\left(\int\hat p^{1+2\eta}\right)^{1/2}
 \left(\int\hat p e^{2C\eta L^2}\right)^{1/2}
$$
uniformly for $2\eta\le1/2$ and $2C\eta<c'$. The integrals here
include scaled time. Summing dyadically proves the claim since
$\alpha>0$.

## Closing the estimate

For small $\epsilon>0$, Cauchy-Schwarz and the exponential moments
above give $\int q F e^{\epsilon(J+F)}dx\le C(1+N(t))$.
Apply Jensen under the probability $qF/E$ when $E>0$ to obtain
$$
 \int q F(J+F)dx
 \le C E\big(1+\log(1+N(t))+\log_+(1/E)\big).
$$
For zero entropy the integral vanishes. The coefficient
$t^{2\alpha-1}(1+\log(1+N(t)))$ is integrable. The joint trace
and Osgood argument of signed mixed comparison now identify all
one-time marginals and then the original path laws. This comparison
remains conditional on reference concentration, score and lower
bounds and the regularity needed to justify the entropy tests.
