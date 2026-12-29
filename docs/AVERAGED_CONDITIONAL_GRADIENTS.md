# Conditional gradients averaged on price cells and entropy comparison

## Scope

Use the joint point case of [two growth estimates](TWO_GROWTH.md)
without its small contrast restriction, and the strip regularity,
integrations by parts and cutoff conditions for
[marginal cancellation](PRICE_SCORE_CANCEL.md) and the
[full scalar form](FULL_TARGET_FORM.md). Retain the global exponential
reference joint score hypothesis with its dyadic integrability,
the mixed trace, density power inputs and fixed-coefficient strip
comparison. Use bounded uniformly elliptic joint coefficients,
bounded drift, uniformly spatially Lipschitz primitives, a bounded
uniformly positive multiplier and full (H). Assume ordinary uniform
first Wasserstein Lipschitz continuity in price of the reference
factor sections near zero, as in
[conditional translations](CONDITIONAL_TRANSLATIONS.md).

Under these assumptions the joint laws at every date and then the
trajectory laws agree. We do not assume ordering of the multiplier,
a bound on its contrast beyond the fixed primitive bounds, a
conditional score test, or a bound on second derivatives of the
conditional density. The global joint score and the reference
transport hypotheses remain substantial. This is an analytical
argument, not a Lean certificate.

## 1. The averaged derivative assertion

Write $r=qR$ for the reference density and $h=t/(1+|x-x_0|)$.
For fixed $N>1$ and $C_*>0$ consider dyadic price intervals $I$
of length $d$ with $t^N\le d\le C_* h(t,x)$ for some $x\in I$
and $|x-x_0|\le t^{-N}$. Use a fixed dyadic grid.
Outside dates of vanishing fraction on shrinking dyadic slabs,
uniformly on these cells,
$$
 \int_I\int (|R_x|+|R_y|)\,dy\,dx=o(1). \tag{1}
$$
This is scale invariant in price. In particular it need not give
the corresponding estimate at every individual price.

We give details of the parabolic regularity needed to differentiate
the translation estimates. Partition a slab $[s,2s]$ for each
price mesh $d$ into time blocks of length $d^2$, extending the
last block if needed. Keep rectangles that contain at least one
price and date satisfying the cell conditions and the scalar
good-date bound of conditional translations. Choose one such
point $(t_*,x_*)$ per rectangle and set $q_*=q(t_*,x_*)$.
For any other good point of the same rectangle the corresponding
$q$ is comparable to $q_*$. Indeed the proof of (2) in conditional
translations bounds the absolute change of log density at that
date over $O(d)$ by a constant. For the earlier of two good dates,
convolving this local lower bound over a radius equal to the square
root of the time gap gives the lower comparison at the later date.
For the upper comparison convolve the global upper ratio (2)
with the Gaussian upper kernel. The time gap is at most $d^2$ and
$d\le C_*h$ at the earlier point, so this is uniformly bounded.
In particular $q(t,x)\asymp q_*$ throughout the price interval
at each retained good date satisfying the mesh conditions.

Scale space by $d$ and time by $d^2$, partitioning the factor line
into cells of length $d$ indexed by $j$. On each enlarged unit
space-time box about a price-time rectangle and factor cell use
the rescaled function $u_j=d r/q_*$. We take fixed concentric
enlargements, for example by four units in each direction.
Then
$$
 \sum_j\sup_{\rm enlarged}|u_j|\le C . \tag{2}
$$
Indeed start the joint kernel at $t_*-10d^2$ (increase 10 for
larger boxes). The Gaussian upper bound at scaled time bounded
above and below gives a sum of Gaussian factor weights with
uniformly bounded overlap. The remaining integral is bounded by
$$
 C q_*^{-1}\int q(t_*-10d^2,w)d^{-1}
                  \exp(-c|w-x_*|^2/d^2)\,dw .
$$
This is bounded by the future scalar convolution argument in
section 1 of conditional translations: take the future date
$t_*+B d^2$ with $B$ large, use the lower kernel from the past
and the upper kernel from $t_*$. Here $d/h$ need only be bounded
above. All enlarged boxes lie at positive times for small $s$.

## 2. Interior splitting of the density

In scaled variables each $u=u_j$ solves
$$
 u_\tau=\operatorname{div}(A\nabla u+B u)
$$
where $A$ is half the joint covariance, spatial Lipschitz constant
$O(d)$, and $|B|\le C d$ from the drift and first derivatives
of the covariance. Indeed the conditional transport bound makes
the reference calibrated mean spatially Lipschitz. For each fixed
finite $p>2$ we claim on an intermediate box
$\|\nabla u\|_p\le C_p\sup_{\rm enlarged}|u|$, and on a smaller
box containing the unit cell with a fixed margin we can write
$$
 u=v+w,\quad
 \|\nabla w\|_p\le C_p d\sup_{\rm enlarged}|u|,\qquad
 \sup|\nabla^2 v|\le C_p\sup_{\rm enlarged}|u| . \tag{3}
$$
The derivatives are spatial. For detail freeze $A_0(\tau)$ at
the spatial center. For the zero-initial heat equation with this
matrix and forcing $\operatorname{div}f+g$, the spatial gradient
has space-time $L^p$ bound $C_p(\|f\|_p+\|g\|_p)$ on bounded time
intervals. For the divergence part the kernel is the causal
second derivative of the Gaussian of covariance $2\int A_0$.
Its size is bounded by $C\rho^{-4}$ in parabolic distance in
two space dimensions, with spatial derivative $C\rho^{-5}$
and time derivatives in either time variable $C\rho^{-6}$
almost everywhere, using absolute continuity away from the pole.
Across the time diagonal off the pole the Gaussian vanishes to
all orders. The $L^2$ bound follows by spatial Fourier transform
and time convolution domination by
$C|\xi|^2 e^{-c|\xi|^2(\tau-\sigma)}1_{\sigma<\tau}$.
The parabolic Calderón-Zygmund theorem gives the stated $L^p$
bound. The first derivative kernel for $g$ is time integrable
on bounded intervals.

For a smooth space-time cutoff $\chi$ the equation of $\chi u$
with principal matrix $A$ has divergence forcing
$\chi B u-2u A\nabla\chi$ and ordinary forcing
$u(\chi_\tau+\operatorname{div}(A\nabla\chi)-B\cdot\nabla\chi)$.
Move $(A-A_0)\nabla(\chi u)$ into the divergence forcing and
absorb its $C_p d$ coefficient, extending the difference by zero
outside the box. This proves the intermediate gradient bound.
Equivalently invert the gradient equation by a Neumann series in
both $L^2$ and $L^p$ to justify it starting with local energy
regularity. The latter follows from the divergence equation by
the local energy inequality or the retained strip regularity.
Repeat with a smaller cutoff supported within the intermediate
box. Define $w$ by heat convolution of the divergence of
$(A-A_0)\nabla(\chi u)+\chi Bu$. This gives the first bound of
(3). All remaining forcing is supported away from the smaller
box where $\chi=1$, so differentiating the Gaussian there gives
the stated second derivative bound for $v$.

## 3. Simultaneous good dates and difference quotients

By (2), (3) and Minkowski, the sum over $j$ of the scaled spatial
$L^1$ norms of $\nabla w_j$ on the smaller boxes, as a function
of scaled time, has $L^p$ norm at most $C_p d$. Outside a fraction
$C_p d^{p/2}$ of each time block that sum is at most $\sqrt d$.
On a slab there are at most $C_N s^{-2N-2}$ price cells over all
relevant dyadic meshes, by $d\ge s^N$ and the price cutoff.
For each cell sum exceptional lengths over the time blocks before
taking the union over cells. Since $d\le 2C_*s$, choosing
$p>4N+6$ gives a vanishing slab fraction. Discard also the original
scalar bad dates. All constants may depend on $p,N,C_*$.

On a remaining date write $Q=q/q_*$ in scaled price and
$U=d r/q_*$ in scaled space, so $U/Q=dR$. For either spatial
direction $i$ and fixed $0<\delta<1/2$, (3) and the fundamental
theorem of calculus give on the unit price cell times the entire
scaled factor line
$$
 \|\partial_i U-\Delta_{\delta,i}U/\delta\|_1
 \le C\delta+2\sqrt d ,
$$
where $\Delta$ is forward difference and the smaller boxes include
the shifted cells. Use each box's own splitting for its cell.
Integration in factor gives the same estimate for $Q$ in the price
direction. Since $Q$ is bounded above and below there and on the
shifted interval, the quotient derivative is controlled by these
errors and the quotient translation: explicitly
$$
 \Delta U-(U/Q)\Delta Q=Q_{\rm shifted}\Delta(U/Q).
$$
For the errors from $Q$ use $\int (U/Q)\,dy_{\rm scaled}=1$.
For a factor shift $Q$ does not change. By conditional translations
the integrated quotient difference is $o(1)$ for fixed $\delta$,
uniformly since $d/h$ is bounded. Thus the limsup of the scaled
gradient norm of $U/Q$ is at most $C\delta$. Sending $\delta$
to zero proves (1), with the scale factors canceling exactly.

## 4. Absorbing the exceptional prices

Suppose entropy is positive somewhere. Use $E,F,H,P,R,S,L$ of
[conditional score comparison](CONDITIONAL_SCORE_IN_PROBABILITY.md),
and write $Y=1+\log(1/E)$ to avoid confusing it with the factor.
The two growth estimates give $c/t\le Y\le C t^{-P_0}$ for some
finite $P_0$ by forward and backward integration. The stronger
five-thirds barrier and ordering are not needed. Keep a positive
fraction of the dissipation in the derivation of (3) of that note:
$$
 tE'+c t\mathcal D_{\rm tot}\le
 CE[1+t b(t)(1+(tY)^{1/4})]+C\int qH^2 N_f[S],
$$
where $\mathcal D_{\rm tot}=\int q\mathcal D^2$, $N_f=P+R$,
$S=t|\nabla\log R|^2$ and $\int q N_f[e^{\lambda S}]\le e^L$.
Here $L$ has bounded dyadic first averages. A further useful bound is
$$
 t\int q|H_x|^2\le C t\mathcal D_{\rm tot}+CE(Y+L). \tag{4}
$$
Indeed differentiating the square-root difference costs at most
a constant times $P[|\partial_x\log(P/R)|^2]$ plus the integral
of $(\sqrt P-\sqrt R)^2|\partial_x\log R|^2$. The first is
bounded by $C(\mathcal D^2+K^2H^2)$ as in marginal cancellation,
with $K^2=1+N_f[S]/t$. For the second use the global exponential
moment and mass $\int qH^2\le E$ by Jensen. The same Jensen bound
applies to $H^2 N_f[S]$.

As in conditional score comparison discard $l>M\sqrt{tY}$ at
cost $CE(1+L)$ for large fixed $M$, and split at
$S=\epsilon(Y+L)$ and $S=K_0(Y+L)$ for large fixed $K_0$.
The low and high costs are $2\epsilon E(Y+L)$ and $CE$.
On the middle range let $A=\{S>\epsilon(Y+L)\}$.
Cover the interior by full dyadic cells of one length
$d\asymp\sqrt{t/Y}$. These satisfy the hypotheses of (1)
for fixed sufficiently large $N,C_*$ by the polynomial bounds
and $Y\ge c/t$. On good dates (1) gives uniformly
$$
 \fint_I R[A]\,dx\le
 \frac{\sqrt{t/(\epsilon Y)}}{d}
 \int_I\int|\nabla R|\,dy\,dx=o(1).
$$
For fixed $m>1$ the prices with $R[A]>e^{-m}$ have vanishing
relative length in each cell. On all other prices the conditional
entropy tilt gives $H^2 N_f[A]\le C F/m$ as in the linked proof.

Let $\omega(t)$ be the largest exceptional fraction in a cell.
By comparability of $q$ there and the one-dimensional interval
supremum estimate, their union $B$ inside the cover satisfies
$$
 \int_B qH^2\le C\omega(t)
       \left(E+d^2\int q|H_x|^2\right).
$$
Discard dates with $L>Y$ as well, a vanishing fraction by $Y\ge c/t$.
Multiplication by $2K_0(Y+L)$ and (4) now costs at most
$C K_0\omega(t)(EY+t\mathcal D_{\rm tot})$.
Absorb the dissipation for small times. On discarded dates use the
unrestricted Jensen estimate instead.

After division by $EY$, integration against $dt/t$ gives
$\limsup\log Y/\log(1/t)\le C(\epsilon+K_0/m)$.
Indeed $b$ is integrable, $(1+L)/Y$ is logarithmically integrable,
the discarded dates have zero logarithmic frequency and $\omega$
tends to zero on good dates. Send $m$ to infinity and $\epsilon$
to zero, contradicting $Y\ge c/t$. Entropy therefore vanishes,
and strip comparison followed by continuity identifies path laws.

This removes the conditional derivative assumption in this setting.
It does not derive reference transport, the global joint score bound
or the strip assumptions from (H), (L), (C), and does not address
unbounded or degenerate joint coefficients.

[Scalar midpoint comparison](SCALAR_MIDPOINT_AFFINITY.md) replaces Wasserstein transport by two scalar tests.
