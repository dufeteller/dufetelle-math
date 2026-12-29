# Recover a centered moment from nearby good prices and dates

Use [time-window Fisher entrance](TIME_WINDOW_FISHER_ENTRANCE.md)
with its coefficient, price doubling and integrated Fisher assumptions.
Drop the pointwise centered second moment. In its place the following
local averaged test suffices. Put $\delta=1/50$, $R=(1+(x-x_0)^2/t)^{1/2}$,
$I_\tau=[t-\tau t/R^2,t]$, $B_\tau=[x-\tau\sqrt t,x+\tau\sqrt t]$.
For all dyadic $\tau\le1/4$ assume
$$
 \frac1{|I_\tau|}\int_{I_\tau}
 \frac{\int_{B_\tau}\mathrm{Var}(Y_s\mid X_s=l)\,q_s(dl)}
      {t\,q_s(B_\tau)}\,ds\le C\tau^{-\delta}. \tag{1}
$$
This only averages within-price variances. It does not charge variation
of the conditional centers across the window. In fact only a single
good point at each scale is used below.

## 1. Select a point before taking the trace

At each $(t,x)$ and $\tau$ apply Markov to the Fisher-window
average and (1) simultaneously, with thresholds four times their
respective bounds. At least half the dates meet both tests. Choose
a regular such $s_\tau$ and then an $l_\tau\in B_\tau$ with
conditional variance at most $8Ct\tau^{-\delta}$. These choices
can be made where the conditional law agrees with the Sobolev
representative: price has a space-time density by scalar smoothing,
and the interval has positive price mass. No measurable choice
over base points is needed.

The dyadic argument of Sections 1–3 of the parent note through the
identification of the limit uses no centered moments. It gives for
the scaled conditional density $f$ at $(t,x)$, in coordinates
$z=(y-y_0)/\sqrt t$, the estimate
$$
 \|f-f_{\tau,x}\|_1\le C\tau^{19/100}
$$
where $f_{\tau,x}$ is the conditional density at $(s_\tau,x)$
in the same coordinates. Indeed these selected times can be used
as the good sequence with the enlarged fixed threshold, summing
the adjacent-date errors. Moving the good slice from $x$ to
$l_\tau$ costs at most $C\tau^{(1-\delta)/2}$ by its Sobolev
bound, so
$$
 \|f-g_\tau\|_1\le C\tau^{19/100},\qquad
 \operatorname{Var}_{g_\tau}(z)\le C\tau^{-1/50}, \tag{2}
$$
where $g_\tau=f_{\tau,l_\tau}$. The uniform scaled $L^4$ bound
and translation modulus of the limiting densities are retained.

## 2. A median prevents the centers from escaping

Let $a$ be any median of $f$ and $b_\tau$ the mean of $g_\tau$.
At all sufficiently small dyadic scales, the first error in (2)
is less than $1/4$. By Chebyshev an interval of radius
$C_1\tau^{-1/100}$ about $b_\tau$ carries at least $7/8$ of
$g_\tau$, hence more than half of $f$. It contains every median.
Consequently $\int |z-a|^2g_\tau dz\le C\tau^{-1/50}$ and
$$
 \mathbb P_f(|z-a|>M)\le
 C(\tau^{19/100}+M^{-2}\tau^{-1/50}).
$$
Take a dyadic scale comparable to $M^{-200/21}$ for large $M$.
This yields a uniform tail $C M^{-38/21}$. In particular
$k=7/4<38/21$ gives a uniform centered moment of order $k$
by tail integration and Jensen, including after replacing the
median by the mean. No convergence of the means of the chosen
good slices was assumed.

## 3. Match the compactness and energy exponents

Use $p=9/8$ instead of $6/5$ in the parent argument.
For centered scaled densities the $L^4$ bound and moment of order
$7/4$ imply
$$
 \int_{|z|>M}|z|^{9/8}f^2
 \le M^{-1/24}
 \left(\int |z|^{7/4}f\right)^{2/3}
 \left(\int f^4\right)^{1/3}.
$$
Thus the weighted compactness proof goes through. The same
center chaining uses only a fixed mass in a bounded centered
interval. The moving floor has decay exponent $9/8$, dominated
in the derivative estimates by the faster kernel tail $7/4$.
Take $0<\alpha'<\min(\alpha,1/16)$ to ensure $p>1+2\alpha'$.
The calibrated clock and critical closure are unchanged with
these exponents, giving path uniqueness on the whole horizon.

This is an alternative to a uniform variance assumption. The
factor SDE alone bounds the unconditional expected variance by
$Ct$ by total variance, but dividing by the price-window mass
does not give (1) uniformly in the wings. Neither this local
test nor the Fisher-window hypothesis has been deduced from
(H), (L), (C). No Lean verification is claimed.
