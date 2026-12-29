# Critical growth in the wings with discrete changes of metric

Use [two-weight entrance](TWO_WEIGHT_EXACT_ENTRANCE.md), retaining
(1), the uniform chi-square approximation and the polynomial upper
bound on $w$. Keep the local strip regularity and translation
requirements between reset dates, with one-sided traces. Allow
locally finitely many reset dates in $(0,T]$ accumulating only at
zero. Suppose at a reset $u$ that $w(u+)\le e^{J_u}w(u-)$,
$J_u\ge0$. Replace the subcritical derivative bound by
$$
 t\{(\partial_t\log w)_++|\nabla\log w|^2\}
 \le A(t)+B(t)R^2,\qquad R^2=1+(x-x_0)^2/t ,
$$
with nonnegative locally bounded $A,B$. Only the positive part of
the time derivative enters. The following are sufficient:
for some $\kappa$ allowed by Section 2 of the parent note and
$0\le p<2\kappa$,
$$
 A(t)\le C(1+t^{-p}),\qquad
 \sum_{0<u\le t_*}u^{2\kappa}J_u<\infty,\qquad
 \liminf_{s\downarrow0}
 \frac{\int_s^{t_*}B(t)dt/t}{\log(t_*/s)}=0. \tag{1}
$$
Then path uniqueness holds. This permits full quadratic growth at
some dates, including arbitrarily early dates. No assertion is made
for an unrestricted constant critical coefficient.

## Proof

On every positive strip use the finitely many metrics successively.
The first energy uses none of their derivatives. Its local regularity
comes from the conditional moment estimate (1) of the parent note,
so the initial exponential estimate survives all changes of metric.
The universal tail bounds and Cauchy–Schwarz transfer it uniformly
to both traces of every second energy. With the parent normalization
$F=c_0 t^M\int wP^2\le1/2$, wherever $F>0$ write $Y=\log(e/F)$.
Then $Y(t)\ge c t^{-2\kappa}$ near zero. Constants are uniform by
the common polynomial upper bound.

Between resets the proof of approximate symmetrization gives
$$
 F'\le (C/t)[(1+A)F+B F Y].
$$
Indeed the only change is the estimate of the integral against
$R^2$. The normalized energy measure has mass $F$ and uniform
Gaussian tails in $X=(x-x_0)/\sqrt t$. Splitting at $X^2=C_1Y$
bounds its second moment by $C F Y$. The constant $C$ does not
depend on the local translation constants or on $A,B$. It includes
the fixed normalization exponent, ellipticity and approximation
constants. For positive $F$ this yields
$$
 (\log Y)'\ge -C B/t-C(1+A)/(tY).
$$
Across a reset, $Y(u-)\le Y(u+)+J_u$ by the weight comparison.
Consequently the loss of $\log Y$ in forward time is at most
$J_u/Y(u+)$, using the *new* energy in the denominator. The trace
comparison is legitimate because the same state tail occurs on
both sides by weak continuity and the local strip chain rule.

If $F(t_*)>0$, it is positive back to every positive date:
zeros propagate on compact strips by Osgood and through resets
by the weight inequality. Integrating backwards therefore gives
$$
 2\kappa\log(1/s)-O(1)
 \le\log Y(s)
 \le O(1)+C\int_s^{t_*} B(t)\,dt/t .
$$
The other terms are bounded by (1) and the initial lower bound
on $Y$. This contradicts (1). The proof equally allows the liminf
in (1) to be strictly below $2\kappa/C$ with the constant in the
displayed differential estimate. The law identification and
fixed-mean restart of the parent note apply unchanged.

## Concrete variants

* If the relative derivative cost is at most $C R^2$ and is
$o(R^2)$ uniformly only on $R\ge t^{-\nu}$, $0<\nu<\kappa$,
take $A=Ct^{-2\nu}$ and $B$ the outer supremum of the cost
divided by $R^2$. No gain in the central region is needed.
* Full critical cost on intervals $e^{-n^2-1}<t<e^{-n^2}$
and bounded cost elsewhere satisfies (1) by counting intervals.
* Metrics may be frozen in time on subintervals with at most
$C2^{n\delta}$ resets in $[2^{-n-1},2^{-n}]$ and
$J_u\le C(1+n)$ there, for $\delta<2\kappa$. The reset series
then converges. This requires verifying the same approximation
throughout each subinterval and the spatial derivative bound.
No time derivative of the reference density is involved.

These conditions are extra analytic inputs. The scalar inequality
alone cannot settle arbitrary critical costs: $F(t)=\exp(-t^{-a})$
satisfies $F'=(a/t)F\log(1/F)$ and has the required exponential
upper bound for $a>2\kappa$. This is not a stochastic counterexample.
No Lean verification is claimed.
