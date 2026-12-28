# Conditional moments in a clock defined by a squared price excess

[Integrated excess clock](EXCESS_AVERAGE.md) removes the temporal modulus under spatial compactness.

## Alternative conditional theorem

Use [the full price hypothesis comparison](PRICE_TAIL_H.md) without
its moment gradient condition. Keep all other hypotheses, including
the reference exponential score test, smooth bounded multiplier,
positive-strip regularity and matching initial levels. Set
$n=E_r[V\mid X=x]$, $j=E_r[V^2\mid X=x]$. For every fixed $a_*>0$
on either ray $|x-x_0|\ge a_*$ assume:

* The spatial oscillations of $n,j$ over pairs on that ray at distance
  at most $t$ tend uniformly to zero as $t\downarrow0$.
* Uniformly there, $\sup_{t\le u\le t+t^2}(n(u,x)-n(t,x))_+\to0$.

Then the original trajectory laws agree. These are additional
assumptions on the reference. They involve no bounds on spatial
derivatives at zero, no time modulus of the second moment and only
upward increments of the first. In particular short downward moves
are not excluded by the temporal test. The proof uses the second
moment equation to propagate a high variance over a short interval
in a new clock, **not** to claim unconditional temporal continuity.

## Uniform tail localization

Fix an outward sign $e=\pm1$ and threshold $l\ge a_*$.
Write $Z=e(X_t-x_0)-l$, $Q=\Pr(Z>0)$ and $C=E[Z_+^2]$.
For any integer $k\ge0$, [outward tail drop](PRICE_TAIL_H.md)
gives $\Pr(Z>kbt)\le 2^{-k}Q$ with fixed $b>0$. Consequently
$$
 E[Z_+]\le c t Q,\qquad 0<C\le c t^2 Q.
$$
Moreover $E[Z_+^2 1_{\{Z>bt\}}]\le C/2$ does **not** follow
directly from that inequality. Instead, to control the probability
weighted by $Z_+^2$, put $h=bt$. For $k\ge1$,
$$
 E[Z_+^2 1_{\{Z>kh\}}]
 \le h^2\Pr(Z>h)\sum_{i\ge k}(i+1)^2 2^{1-i},
 \qquad C\ge h^2\Pr(Z>h).
$$
Thus both the tail probability normalized by $Q$ and the squared
excess measure normalized by $C$ concentrate uniformly within
$O(t)$ of the threshold in the tightness sense. For bounded fields
with the assumed spatial modulus their averages under either measure
differ by $o(1)$ from the threshold value, uniformly in $l$. Indeed
first fix $k$, chain at most $\lceil kb\rceil+1$ increments and
then let $k$ increase. For a bounded field $G(u,x)$ of the full
state one applies this assertion to its conditional expectation
when it has that modulus. We only need it for $n,j$.

## Evolution of the two ratios

Let $N=E_r[Z_+^2 V]/C$, $J=E_r[Z_+^2 V^2]/C$ and
$P=\int_{Z>0} a(t,x)q(t,x)dx$ where the indicator is read as a
function of price. Here $P$ is comparable to $Q$ by (H). Define
$d\tau/dt=P/C\ge c/t^2$ for the fixed threshold. The clock is
finite on each positive compact time interval for each fixed $l$,
by positivity and continuity of $C$.

For $i=0,1,2$ apply Itô to $Z_+^2 V^i$, with $V^0=1$.
The squared excess has continuous first derivative and bounded
weak second derivative $2\,1_{\{Z>0\}}$ in price. Smoothing and
dominated convergence apply by the price density and bounded
coefficients. The terms involving the drift of price, cross
derivatives and the generator of $V^i$ cost
$O(E[Z_+]+C)=O(tQ)$ uniformly. Thus
$$
 \frac d{dt} E_r[Z_+^2 V^i]
 =\int_{Z>0} a q\,\frac{E_r[V^{i+1}\mid X=x]}{n}dx+O(tQ).
$$
In particular $C'=P+O(tQ)$ and the first numerator derivative
divided by $P$ is $j(t,x_l)/n(t,x_l)+o(1)$,
$x_l=x_0+el$. Bounded reweighting by $a$ preserves localization.
The second numerator derivative divided by $P$ is uniformly bounded,
with no modulus of the third moment needed.

The quotient rule in the new clock gives, uniformly at small times,
$$
 N_\tau = J/N-N+o(1),\qquad |J_\tau|+|N_\tau|\le C_0 .
$$
Here $N=n(t,x_l)+o(1)$ and $J=j(t,x_l)+o(1)$ by the preceding
localization. All derivative identities hold a.e. for each threshold.
Because $N$ is bounded below, $D=J/N-N$ is uniformly Lipschitz
in this clock. It is nonnegative by the variance identity.

## Contradiction from an upward increment

If $D\ge d>0$ at arbitrarily small times and possibly varying
thresholds, then on a subsequent clock interval of length
$\delta=\min(c/4,d/(2(1+\operatorname{Lip}_\tau D)))$ one has
$D\ge d/2$. Here $c$ is the constant in $d\tau/dt\ge c/t^2$.
For $t\le1$ the clock advances by at least $c/2$ before $t+t^2$,
so this interval fits. The first equation then forces $N$ to
increase by at least $d\delta/4$ at sufficiently small times.
Uniform approximation of $N$ by the threshold mean contradicts the
upward increment hypothesis. Therefore $D\to0$ uniformly on the
rays. Since $j-n^2=ND+o(1)$ at the threshold, the reference
conditional variance tends uniformly to zero there. This implies
[averaged variance](AVERAGED_VARIANCE.md), hence equality at
each date and then equality on path space.

The two original moduli have not been deduced from (H), (L), (C).
Only the scalar algebra of the clock argument is included in Lean.
