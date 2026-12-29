# Time-averaged Fisher with no conditional dispersion hypothesis

Use [two thresholds](TWO_EXCESS_THRESHOLDS.md) with its common-order
or smooth multiplier assumptions. Replace its uniform unit Fisher
bound by precisely (1) of [time-window Fisher](TIME_WINDOW_FISHER_ENTRANCE.md),
with $\delta=1/50$. Do **not** assume a conditional centered moment
or a multiplier dispersion bound. The same nonlinear path conclusion
holds under these remaining hypotheses.

## 1. A stronger estimate at the intrinsic radius

Use Sections 1–3 of the time-window proof through the identification
of the limit, before the centered moment step. They give uniform
scaled $L^4$ densities, ordinary $L^1$ shift modulus $Cr^\nu$,
$\nu=19/100$, in price and factor, and convergence in $L^2$ of
the selected good slices. These suffice for the same Gaussian
tail beyond $C R$ in scaled factor units: a mass $p$ persists
with at least half its value on a scaled price interval of radius
$c p^{1/\nu}$, so the scalar lower-window estimate loses only a
fixed power of $p$ against the Gaussian factor tail. Interpolate
with the fourth-power bound for squared tails. In particular the
absolute scaled moments in a bounded price range are bounded.

Write $R=(1+(x-x_0)^2/t)^{1/2}$, and use units $\sqrt t$ in
both variables. For two terminal slices (allowing a factor
translation) at combined scaled distance $r\le c$ from one another,
one based at $x$, we claim
$$
 \|(f-\widetilde f\,C)_+\|_2\le C R^{-1/2}
 \begin{cases}
 (rR)^{1/4},&rR\le1,\\
 (rR)^{1/2},&rR>1 .
 \end{cases} \tag{1}
$$
The same fixed threshold works in either direction. The multiplicative
slack is essential.

Take the same good dates $s_n$ for the whole inner price interval
as in the time-window proof, with $\tau_n=2^{-n-2}$ and scaled
unit Fisher integral $F(s_n)\le C\tau_n^{-\delta}$, where
$F(s)=1+A_{t,x}(s)$. For any regular date the trace and translation
estimates applied to square roots give, at small scaled shifts $b$,
$$
 \|(f_s-(1+\theta)\widetilde f_s)_+\|_2
 \le C\theta^{-1}\sqrt b\,F(s),\qquad 0<\theta\le1.
$$
Indeed the square-root difference has squared $L^2$ norm at most
$CbF(s)$ and squared $H^{1/2}$ norm at most $CF(s)$.
Interpolate into $L^4$ and use the scalar square inequality.
This works for averages too. For large factor translations use
the uniform-in-price bound $CF(s)$ on the density $L^2$ norm at
that date. Thus polynomial kernel averaging costs the same order.

## 2. Summable relative comparison of good dates

Fix a price in the inner half-window. On the entire interval
$I_{\tau_n}$ use a fixed narrow price bump and the positive
polynomial factor kernel of the two-threshold proof, both at
scaled width $b_n=c_0\tau_n^{2/5}/R$. Let $G_s$ be the normalized
factor profile so obtained. The absolute joint equation gives
$$
 |\partial_sG_s|\le C(t b_n^2)^{-1}(G_s+E_s),
 \qquad \|E_s\|_2\le C\sqrt{b_n}F(s).
$$
Indeed compare each factor convolution in the price support to
twice its bump average by the preceding estimate at $\theta=1$.
Doubling bounds the normalized absolute derivative measures and
the factor kernel has relative derivative bounds. This holds for
almost every intervening date. Integrating in either direction
between the two good dates costs a factor $\exp(C\tau_n^{1/5})$
and an additive $L^2$ excess at most
$C\tau_n^{1/5}\sqrt{b_n}\tau_n^{-\delta}$ by (1) of the
time-window proof. No pointwise bound at intermediate dates enters.

At both endpoints remove the smoothings with threshold
$1+\tau_n^{1/25}$ by comparing the raw slice directly to each
shifted slice and conversely. The combined comparison in either
direction thus has factor at most
$\exp(C\tau_n^{1/25})$ and additive excess bounded by
$$
 C R^{-1/2}\tau_n^{1/5-1/25-\delta}
 = C R^{-1/2}\tau_n^{7/50}.
$$
The products are bounded and the errors sum from $n$ onward to
at most a constant times the first bound. Pass to the terminal
slice by the already established $L^2$ convergence. This argument
is uniform over the inner prices and commutes with translation
of the resulting factor profiles.

Compare both terminal slices through the same good date $s_n$.
The intermediate comparison costs $C\sqrt r\,\tau_n^{-\delta}$
with fixed threshold. For $rR\le1$ take $\tau_n$ comparable to
$(rR)^2$ (the zero shift is trivial). The two powers of $rR$
are $7/25$ and $1/2-2\delta$, both above $1/4$. For $rR>1$
use the first good date. This proves (1).

## 3. Apply the two thresholds with a narrower floor

Keep $S=N+R$ in all convolution scales and clocks, but replace
$S$ by $R$ in the probability floor alone, using density
$c R^{-1}(1+z^2/R^2)^{-2}$ in base factor units. Its logarithmic
derivatives satisfy the same bounds since
$\sqrt t|\partial_x\log R|+t|\partial_t\log R|\le C$.
For the tail estimate split at $C'R$, choosing $C'$ sufficiently
large even at $R=1$; the polynomial inverse floor times the
squared Gaussian tail is then uniformly small. The floor on the
inner part costs $C_{\eta,C'}R$.

The coarse excess in Section 2 of the two-threshold proof is now
$O_{A,M}(S^{-\nu})$ in $L^1$, enough since it is multiplied only
by a fixed $K$. This uses the ordinary shift modulus and finite
kernel moments. In Sections 3–4 use (1) at the actual dates.
On the auxiliary support $R(s,l)\asymp R$ for $N$ sufficiently
large after $B,A$, since $B/S$ is small and $s\ge t/2$.
Thus the layer error in (2) there is at most
$C e^{-B}\sqrt B/\sqrt R$ with a fixed larger multiplicative
threshold. The two restricted endpoint errors are respectively
$C\alpha^{1/4}/\sqrt R$ and $C\gamma^{1/4}/\sqrt R$, since
$R/S\le1$. The same parameter order gives a fine excess
$\xi/\sqrt R$ and hence exactly the required floor estimate.
The constants multiplying the signed comparison remain independent
of $M$. The two kernels still share a floor.

Finally the wide-bump estimates in the delayed switch use the
ordinary modulus, replacing $O_L(R^{-1/2})$ by $O_L(R^{-\nu})$.
After scaling, spatial derivatives of the mean and its delay cost
$O_L(1+R^{1-\nu})$, and the lower order time errors cost
$O_L(1+R^{2-\nu})$. Both spatial squares and time errors are
strictly subquadratic and so admit any small quadratic coefficient
plus a constant. The switch payment, critical closure, later strips
and separate fixed-mean path restart are unchanged.

The short-window bound is stronger than plain time integrability.
This does not derive it from (H), (L), (C), or remove bounded
ellipticity, scalar doubling, the joint point or the other parent
coefficient restrictions. No Lean verification is claimed.
