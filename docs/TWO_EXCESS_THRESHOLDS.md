# Two excess thresholds remove Fisher nonconcentration

In [common factor order](COMMON_FACTOR_ORDER.md), hence also
[delayed mean](DELAYED_CONDITIONAL_MEAN.md), replace the spatial
Fisher modulus by just
$$
 \mathop{\rm ess\,sup}_{t,x}\sqrt t
 \int_{x-\sqrt t}^{x+\sqrt t}\int
 |\nabla_{l,y}\sqrt{\pi(t,l,y)}|^2\,dy\,dl<\infty .
$$
Keep the other assumptions, including scalar intrinsic doubling.
The conclusion is unchanged. This argument concerns one reference
law. It uses no uniform absolute continuity of the Fisher integrals.

## 1. The two estimates needed

Use the units and kernels of [the strip proof](NONCONCENTRATING_FISHER_VARIANCE.md).
Write $S=N+R$, $d=\sqrt t/S$, $h=M/S$, $M\ge1$, and take
$s\in[t-Ad^2,t]$ with $N^2>2A$. Work in factor units
$z=(y-y_0)/\sqrt t$ throughout. Let $f$ be the terminal slice at
$x$, $r_s$ the product spatial convolution of the slice family at
date $s$ and center $x$ with physical widths $Md$, and $r_*$
its normalized short-window average. We prove
$$
 \|(f-C_A r_*)_+\|_1\le C_{A,M}/S,\qquad
 \|(f-K r_*)_+\|_2\le \xi/\sqrt S . \tag{1}
$$
Here $C_A\ge1$ is independent of $M,N$ and bounded for bounded $A$.
For every $\xi>0$ the second threshold $K\ge C_A$ may depend
arbitrarily on $A,M,\xi$, but not on $N,t,x$ for sufficiently
large $N$.

Indeed, let $e=(f-C_A r_*)_+$ and split it as
$\min(e,K r_*)+(e-Kr_*)_+$. For the final floored density
$r_b\ge(1-2\eta)r_*$ the squared weighted norm of the first part
is at most $K C_{A,M}/((1-2\eta)S)$. The second part has squared
weighted norm at most $C_\eta\xi^2$ on $|z|\le C'S$ by the floor,
and exponentially small outside by the unchanged squared-density
tail estimate. Thus first choose $\xi$ small, then $N$ large.
For $\min(f,C_A r_*)$ the original chi-square argument uses only
$C_A$ times the signed comparison error $\|f-r_*\|_1$.
In particular **no signed comparison error is multiplied by $K$**.

## 2. Coarse threshold

The unit bound still gives the uniform square-root trace in
$H^{1/2}$ and the $L^2$ square-root translation bound $C\sqrt r$
at scaled distance $r$ in price or factor. Consequently the positive
excess over twice a translated density has $L^1$ norm at most $Cr$
and $L^2$ norm at most $C\sqrt r$, by the same square and interpolation
inequalities. These bounds extend to large shifts by uniform norms,
and to averages by convexity. The Gaussian tail argument needs only
these unit bounds.

Repeat Section 2 of the strip proof in $L^1$ for positive excesses.
Each price comparison inside the narrow bump costs $C/S$, so the
absolute differential estimate has error of $L^1$ norm $C/S$
inside the parentheses. Forward integration costs $C_A/S$.
Undoing the terminal smoothing and passing to the full convolution
cost $C_{A,M}/S$ by the finite first moment of the kernels.
All multiplicative factors remain independent of $M$. This proves
the first bound in (1). The ordinary signed estimates of the delayed
switch still use only the square-root translation bound $C\sqrt r$.

## 3. An auxiliary exponential price test

For the second threshold write $u=(l-x)/d$ and take a fixed
smooth cutoff $\beta$ equal to one on $[-1,1]$, zero outside
$[-2,2]$, between zero and one. For $B\ge2$ set
$$
 \psi(l)=\exp(-k\sqrt{1+u^2})\beta(u/B).
$$
For each fixed $B$ take $N$ sufficiently large compared with $B,A$.
On this support the local doubling radii at all comparison dates
are at least $c d$, since $R(s,l)\le C(R(t,x)+B/S)$.
For $Q_s=q_s([x-c_0d,x+c_0d])$ with fixed small $c_0>0$,
the mass at $j\le |u|\le j+1$ is at most $C e^{Cj}Q_s$
by a chain of radius $c_0d$ intervals. Choose $k$ larger than
this exponent plus two. Then $Z_s=\int\psi\,dq_s\asymp Q_s$
with constants independent of $B$, and
$$
 d|\psi'|+d^2|\psi''|\le C_k\psi+
 C_k e^{-k|u|}1_{B\le|u|\le2B}.
$$
The last term has integral at most $C e^{-B} Z_s$.
The price equation therefore gives $|Z'_s|\le C d^{-2}Z_s$.
All tests are fixed in physical coordinates over the window.

Write $g_{s,l}$ for the factor convolution at width $h$ and
$G_s=Z_s^{-1}\int\psi(l)g_{s,l}\,dq_s(l)$. In the joint weak
equation the factor kernel derivatives cost at most $C/d,C/d^2$
relative to the kernel in physical coordinates. Bounded coefficients
and the preceding derivative bounds give
$$
 |\partial_sG_s|\le C d^{-2}(G_s+E_s),\qquad
 \|E_s\|_2\le C e^{-B}\sqrt{B/S}. \tag{2}
$$
Indeed only the cutoff layer needs comparison: there
$\|(g_{s,l}-2G_s)_+\|_2\le C\sqrt{B/S}$ by pairwise comparison
on the support. Integrate this excess against the last derivative
term divided by $Z_s$, absorbing the multiple of $G_s$.
In particular the growth constant does not depend on $B$.
Forward integration gives
$\|(G_t-e^{CA}G_s)_+\|_2\le C_A e^{-B}\sqrt{B/S}$.

## 4. Enter and leave the auxiliary comparison

Fix $0<\alpha<c_0$. At the terminal date restrict the normalized
price test to $|u|\le\alpha$ and the factor convolution to shifts
of size at most $\alpha/S$ in base units, renormalizing both.
Their retained product mass is at least $p_{\alpha,M}>0$
independently of $B$ by doubling and positivity of the kernel.
The doubly restricted average is bounded by $G_t/p_{\alpha,M}$.
Comparison with $f$ by small translations gives
$$
 \|(f-4G_t/p_{\alpha,M})_+\|_2\le C\sqrt{\alpha/S}.
$$
At the past date replace each price $l$ in $G_s$ by a uniform
Lebesgue average over $[l-\gamma d,l+\gamma d]$, $0<\gamma<1$.
The excess over twice this new mixture costs $C\sqrt{\gamma/S}$
in $L^2$. Its price mixing density is at most $1/(2\gamma d)$
on $|u|\le2B+1$ and vanishes elsewhere, hence is dominated by
$C_{B,M,\gamma}$ times the full polynomial price kernel.
This step requires no bounded density ratio for the price law.

Compose these inequalities and (2). For some finite $K$ the
$L^2$ excess over $K r_s$ is bounded by
$$
 S^{-1/2}\left[C\sqrt\alpha+
 C_A p_{\alpha,M}^{-1}(e^{-B}\sqrt B+\sqrt\gamma)\right].
$$
Choose $\alpha$ first, then $B$ large and $\gamma$ small, then
$N$ large. Averaging in $s$ proves the second bound in (1).
Slice calculations are for almost every terminal date and price;
the averaged weak equations use their absolutely continuous versions.

## 5. Consequence

The auxiliary test never enters the energy weight. Its parameters
are chosen after the signed-error tolerances and before taking $N$
large. Neither the critical derivative coefficient nor the switch
cost changes. The same argument applies on later strips with the
fast kernel. Thus the parent energy closure gives equality at each
date, followed separately by the fixed-mean path restart under the
parent hypotheses. The uniform-in-time unit Fisher bound itself
remains an additional assumption, as do the coefficient, joint point
and scalar conditions of the parent theorem. No Lean check is claimed.
