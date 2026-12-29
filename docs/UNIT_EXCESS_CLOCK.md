# Conditional comparison by one unit of the excess clock

## Result

Use [averaged variance](AVERAGED_VARIANCE.md) with its variance
condition deleted. Retain the joint point start, bounded Lipschitz
spatial coefficients, bounded uniformly elliptic setting, strict
correlation gap, positive-strip regularity and fixed-coefficient
comparison, reference score, density and trace inputs. Use the
full target (H). Assume the following instead of a spatial
compactification or a strengthened scalar hazard estimate.

Write $n(t,x)=R(t,x)[V(t,x,\cdot)]$ and $n_2=R[V^2]$ for the
reference conditional moments. On either ray beyond any fixed
positive price displacement assume:

* The oscillations of $n,n_2$ over outward spatial distances
  at most $Kt$ tend to zero uniformly as $t\downarrow0$, for
  each finite $K$.
* On $[t,t+Kt^2]$ the oscillations of $n$ and of the primitive
  $V$ tend to zero uniformly in price and, for $V$, factor.
  Only the first conditional moment needs this temporal bound.

Then the one-time joint laws and the trajectory laws agree.
Time continuity of $a$ is unnecessary. The multiplier can change
its ordering in the factor. For example $2+\sin(t^{-1/2})\sin y$
satisfies the primitive modulus by the mean value theorem.
The moment and score assumptions for that example remain to be
verified. Versions with the indicated uniform moduli are understood.

It also suffices to impose the two conditions only up to each
polynomial price radius $t^{-M}$, with thresholds and radii fixed
before taking limits. In that case use
[polynomial windows](POLYNOMIAL_PRICE_WINDOWS.md) at the end.

## 1. A time interval chosen separately at each threshold

Fix an outward ray and displacement $l\ge a_*>0$. Write $x_l$
for the corresponding price, $Q_s(l)$ for the outward probability,
$C(s)=E[(X_s^{\rm out}-l)_+]$ and $P(s)=a(s,x_l)q(s,x_l)/2$.
The [linear excess](LINEAR_EXCESS.md) estimate under (H) alone
gives $Q_s(l)\le C_*s P(s)$ and
$Q_s(l+u)\le e^{-u/(C_*s)}Q_s(l)$ after increasing $C_*$.
Thus $C(s)\le C_*s Q_s(l)$ and $k(s)=P(s)/C(s)\ge c/s^2$.
For almost every threshold choose $b\in[t,t+K_*t^2]$ so that
$$
 \int_t^b k(s)\,ds=1.
$$
This is possible for fixed sufficiently large $K_*$ and small $t$,
uniformly even for arbitrarily large $l$. Local integrability
follows from the positive-time scalar bounds at each fixed price.
No upper bound on this clock speed is used.

## 2. Two frozen tests

At the starting date $t$ freeze the spatial multiplier and mollify
it at scale $t$ to a smooth function $G$. Then
$\|G-V(t)\|_\infty\le Ct$, and $G,G^2$ have uniformly bounded
first derivatives and second derivatives bounded by $C/t$.
For $j=1,2$ write
$$
 N_j(s)=E[(X_s^{\rm out}-l)_+G^j(X_s,Y_s)]/C(s),
 \qquad B_j(s)=R(s,x_l)[G^j(x_l,\cdot)] .
$$
Throughout the chosen interval, uniformly in the threshold,
$$
 |N_j(s)-B_j(s)|+|B_j(s)-n_j(s,x_l)|=o(1),\qquad n_1=n.
$$
Indeed the primitive temporal modulus gives the second comparison.
For the first, the normalized excess measure puts mean displacement
at most $2C_*s$ beyond the threshold by integrating the geometric
tail inequality starting at each $l+u$. Split at $Ks$, use the
spatial moduli on the near part and boundedness on the remainder,
then send $K$ to infinity. For polynomial windows use a larger
fixed exponent to include the near part and the short time interval.

The product identities of linear excess imply
$$
 N_j'=k\left\{
 \frac{\operatorname{Cov}_{R(s,x_l)}(G^j,V(s))}{n(s,x_l)}
 + B_j-N_j+O(t)\right\}.
$$
Indeed the undivided errors are $O(Q_s(l)+C(s)/t)$, hence $O(tP)$.
The tests are frozen, so no temporal derivative of $V$ enters.
For simultaneous threshold versions one can first take a countable
dense family of smooth spatial tests on compact sets with cutoffs,
use the integrated identities on rational positive intervals, then
extend by strip continuity of the excess integrals and dominated
convergence with bounded derivatives. Equivalently under the retained
strip regularity the payoff smoothing argument applies at each
threshold with continuous spatial sections.

## 3. Recovering a pointwise variance bound

Write $v(s)=n_2(s,x_l)-n(s,x_l)^2$. Uniform approximation of $V(s)$
by $G$ at the threshold gives
$$
 N_1'=k(v/n+o(1)),\qquad
 |N_2'|\le k(C v+o(1)).
$$
The second bound uses
$|\operatorname{Cov}(V^2,V)|\le 2\|V\|_\infty\operatorname{Var}(V)$
by independent copies. The first-moment temporal hypothesis and
the comparison of $N_1$ with $n$ give $N_1(b)-N_1(t)=o(1)$.
Integrating the first identity on the interval of unit clock length
therefore yields $\int_t^b k v=o(1)$ by positivity and boundedness
of $n$. The second identity now gives
$\sup_{s\in[t,b]}|N_2(s)-N_2(t)|=o(1)$.
Consequently $v(s)=v(t)+o(1)$ there, and unit clock length forces
$v(t)=o(1)$ uniformly in the thresholds. With measurable versions
the bounds hold at the regular starting dates and thresholds.

This proves the required variance condition, even before logarithmic
averaging. The entropy and positive-strip argument of averaged
variance gives the asserted equality of the marginal joint laws
and then the path laws. For the polynomial version apply the same
argument on each window followed by the entropy localization there.

The proof trades a global spatial transport assumption for spatial
moment moduli and a temporal test on $n$ at scale $t^2$. These
remain extra conditions, as do the regularity and entropy inputs.
No derivation from (H), (L), (C) alone or Lean verification is claimed.

[Integrated clock on price shells](INTEGRATED_SHELL_CLOCK.md) gives an alternative without a temporal moment test under spatial peak control.
