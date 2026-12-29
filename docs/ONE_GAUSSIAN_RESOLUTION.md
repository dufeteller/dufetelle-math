# One Gaussian resolution per rectangle suffices

Use the classical assumptions and scalar part of (1) of
[averaged increments](AVERAGED_HELLINGER_TILT.md). In particular
[the scalar bridge class](SCALAR_BRIDGE_SCORE.md) supplies that
scalar part. Replace the entire square-root increment sum by the
following test on **smoothed conditional probabilities only**.
The test still ranges over all terminal centers and dyadic window
parameters. It is not a bound at a single fixed physical scale.

Let $P_b$ be convolution in the two base spatial variables by
the centered Gaussian of covariance $b^2 I_2$. With the notation
of the averaged increments note assume
$$
 \dashint_J \frac1w\int_{|l|\le 12w}\int_{\mathbb R}
 |\nabla\sqrt{P_r f_u}(l,z)|^2 dz\,dl\,du
 \le K D_0,\qquad D_0=\tau^{-\delta-\alpha}. \tag{1}
$$
Only the one resolution $r=\sqrt{\tau}/R$ attached to that base
and window occurs. No estimates on derivatives of the unsmoothed
profile are used to prove the reduction below.

## 1. Transfer to finer resolutions on the original box

Use original base units throughout. For $b=2^{-n}r$ we claim
$$
 \dashint_J \frac1w\int_{|l|\le 16w}\int
 |\nabla\sqrt{P_b f_u}|^2\le
 K' D_0\,4^{n(\alpha+\delta)}. \tag{2}
$$
Write $I_b=|\nabla\sqrt{P_b f_u}|^2$. For $0<c<b$,
$I_b\le P_{\sqrt{b^2-c^2}} I_c$ by Cauchy–Schwarz.
Also $\int I_c(l,z)dz\le K/c^2$ at every price: differentiate
the Gaussian and use Cauchy–Schwarz with the kernel as weight,
then integrate out the factor using conditional mass one.

To prove (2), take $\tau'=2^{-m}4^{-n}\tau$ for a sufficiently
large **fixed** integer $m$. For a new terminal date $ut$ and
price $x+l\sqrt t$ write
$$
 R'=\sqrt{1+((x-x_0)/\sqrt t+l)^2/u},\qquad
 c^2=u\tau'/(R')^2 .
$$
For $|l|\le 20w$ and $2/3\le u\le1$, $R'\asymp R$ with absolute
constants, by the triangle inequality in both directions.
Choose $m$ so $c^2\le b^2/16$ and $c^2\asymp b^2$.
The new time test interval in old units is
$[u-5c^2/4,u-c^2]$, and the new price half-width is
$12\sqrt u(\tau')^\alpha$. Base conversions of normalized Fisher
averages cost bounded factors: physical smoothing in the old
units has width $c$, density in the new factor units gains
$\sqrt u$ and each derivative another $\sqrt u$.

For clarity the resolution $c$ varies with the new center.
Transfer all such tests to the **common** resolution $b$ as
follows. Fix a price grid of mesh $(\tau')^\alpha$ covering
$[-16w,16w]$ with grid centers inside $[-18w,18w]$.
For each grid center and any $s\in J$ there is a terminal $u$
with $u-9c(u)^2/8=s$: continuity gives a root between $s$
and $s+d/2$ since $c^2\le d/16$. These dates lie inside the
allowed strip. The corresponding interval contains a neighborhood
of $s$ of radius at least a fixed multiple of $b^2$. Taking
$O(d/b^2)$ such dates covers $J$ at each grid center.

For each such space-time cell, integrate the convolution bound
for $I_b$ over the central price cell of width $(\tau')^\alpha$.
Inside the new price test interval the cost is bounded by its
full $I_c$ integral. Outside, the Gaussian tail and the pointwise
price bound above cost per unit price and time at most
$$
 K b^{-2}\exp(-k(\tau')^{2\alpha}/b^2)\le K_m .
$$
Indeed $b^2=2^m\tau'/R^2$ and $2\alpha<1$. Constants may depend
on the fixed $m$. Sum the time and price cells: the total of
their test lengths times test widths is $O(dw)$, and (1) at
the new bases gives (2). The same proof gives (2) on $|l|\le17w$
by extending the grid by one cell.

## 2. Removing the smoothing

Use the squared norm integrating over $J$ with normalized time
and price measure $dl/w$ on $|l|\le15w$, and all factors.
For $g=P_{b/2} f_u$ the reverse triangle inequality in Gaussian
probability space gives
$$
 |\sqrt{P_b f_u}(y)-\sqrt g(y)|^2
 \le E|\sqrt g(y+\xi)-\sqrt g(y)|^2,\quad
 \xi\sim N(0,3b^2 I_2/4).
$$
For $|\xi|\le w$ integrate the fundamental theorem along the
segment and use (2) at $b/2$. For the complement use conditional
mass one at every price and the Gaussian tail, which costs
$O(b^2)$ as $w/b\ge R\,2^n\tau^{\alpha-1/2}$.
Thus the norm of this difference is at most
$$
 K r\sqrt{D_0}\,2^{-n(1-\alpha-\delta)} .
$$
The exponent is positive. Telescoping to zero resolution yields
the same estimate with $\sqrt g$ replaced by $\sqrt{f_u}$.
Identification follows from local approximate identity convergence
and Fatou, or directly from classical continuity. No uniform
unsmoothed derivative bound is involved.

To estimate $A_n$ in the parent proof, insert $\sqrt{P_b f_u}$
at both endpoints of each shift in $[-2b,2b]^2$. Both prices
are in $|l|\le14w$ as $b\le w$. The endpoint errors use the
last estimate and the middle difference uses (2) along the segment.
Consequently
$$
 \dashint_J A_n(u)du\le K d D_0\,4^{-n(1-\alpha-\delta)} .
$$
Summation gives precisely the parent increment test. Its explicit
tilt and entropy argument then gives the unsmoothed shrinking
Fisher bound, followed by the conditional one-date and path
conclusions under the remaining hypotheses.

## 3. Interpretation and limitation

The test is a local posterior-mean estimate. Under the measure
$f_u(y')dy'$ with Gaussian observation $y=y'+bZ$, the posterior
is well defined even though the price coordinate has Lebesgue
mass. Gaussian differentiation gives
$$
 4b^2 I_b(y)=P_b f_u(y)\,|E[Z\mid y]|^2 .
$$
The required averaged squared posterior mean therefore has size
$O(dD_0)$ at $b=r$. Jensen alone gives only a constant. Thus
smoothing by itself does not establish (1) from the existence
hypotheses. The classical, scalar and bounded elliptic restrictions
remain. No Lean verification is claimed.
