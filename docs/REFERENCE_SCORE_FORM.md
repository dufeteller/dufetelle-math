# A reference-only test for conditional score costs

## Conditional theorem

Use [local reference regularity](LOCAL_REFERENCE.md) with its
bounded uniformly elliptic joint setting, (H), matched finite
initial levels, mixed trace and scaled density power input,
positive-strip regularity and comparison. Replace the pair score
test by the following condition on the reference alone.
Write $R$ for the reference conditional probability density at
$(t,x)$, $q$ for the price marginal, and
$$
 S=t|\nabla_{x,y}\log R|^2,\qquad
 \Lambda(v)=v\log^{1+\delta}(e+v),\quad \delta>0 .
$$
For each small fixed $\epsilon>0$ assume that a nonnegative
measurable $B(t,x)$ and constant $C_\epsilon$ exist such that
$$
 \int S\,d\mu\le B+C_\epsilon\,\mathrm{KL}(\mu\Vert R)
 +\epsilon t\int|\partial_y\log(\mu/R)|^2\,d\mu ,\tag{1}
$$
for all positive probability densities with finite displayed
entropy and relative Fisher integral. Include $\mu=R$.
The data $B,C_\epsilon$ may depend on $\epsilon$. For some
$\lambda>0$ require
$$
 \operatorname*{ess\,sup}_{0<t<t_*}\int q\exp(\lambda\Lambda(B))\,dx
 <\infty . \tag{2}
$$
It suffices that (1) hold for one sufficiently small structural
$\epsilon$, depending on ellipticity, contrast and the correlation
gap. The original one-time and trajectory laws then coincide.
Only the score test is reference-only. The competitor must still
belong to the comparison class. This alternative does not assert
that the earlier pair condition implies (1).

## Proof

Testing with $R$ gives $R(S)\le B$. This is all that is needed
for the reference mean estimate in local reference regularity:
$|\partial_x n|\le C(1+\sqrt{B/t})$. The uniform price integral
in (2) therefore gives exactly the same local coefficient bounds
and quantitative log score moments. Their transfer to the
competing law in the forward entropy estimate uses its Gaussian
displacement tails and scaled $L^{3/2}$ norm, not the pair
conditional score bound. Thus if entropy is nonzero,
$y=1+\log(1/E)$ satisfies
$\log y\ge c\sqrt{\log(1/t)}$ near zero as in
[averaged scores](AVERAGED_SCORE.md).

For the backward estimate write $P$ for the competing section,
$H^2=\int(\sqrt P-\sqrt R)^2$, $F=\mathrm{KL}(P\Vert R)$ and
$Y=\partial_y\log(P/R)$. Before dropping the favorable
dissipation in the full price form argument, one has
$$
 2E'+c_0\int q\mathcal D^2
 \le C_0\int q H^2 K^2+
 C_0 E[t^{-1}+b(t)(1+(ty)^{1/4})],
$$
where $b$ is integrable, $tK^2=t+(P+R)(S)$ and
$\mathcal D^2\ge c_1 P(Y^2)$ by the centered quadratic form.
All constants precede the choice of $\epsilon$. By (1),
$$
 H^2K^2\le H^2(1+2B/t)+2C_\epsilon F/t+
 (2\epsilon/c_1)\mathcal D^2 .
$$
Here $H^2\le2$. Thus $\epsilon<c_0c_1/(4C_0)$ suffices.
The entropy cost integrates to a constant times $E/t$, with
no smallness constraint on that constant. The remaining term
uses Jensen under $qH^2/E$, completed at zero to mass one:
$$
 \lambda\Lambda\left(\int q H^2 B/E\right)
 \le \log(1+2\int q e^{\lambda\Lambda(B)}/E)\le C+y .
$$
Consequently the same backward integration gives
$\log^{2+\delta}(e+y)\le C(1+\log(1/t))$, contradicting the
forward rate. This establishes entropy equality, followed by
the usual fixed-coefficient identification on positive strips
and continuity at zero.

## Three ways to verify the reference test

### A conditional exponential moment

For any $\eta>0$ the entropy variational inequality gives (1)
with no Fisher cost and
$B=\eta^{-1}\log R(e^{\eta S})$, $C_\epsilon=1/\eta$.
Condition (2) is still required. This is a conditional, rather
than joint, exponential moment.

### Two one-sided curvature bounds

Suppose on the real factor line that $\log R(t,x,y)$ is
separately semiconvex in $x$ and $y$ with both second derivatives
bounded below by $-C/t$. Take positive normalized versions at
each price. For either coordinate $j$ and real number $h$,
$$
 R(t,x,y)\exp(h\,\partial_j\log R)
 \le e^{Ch^2/(2t)} R((x,y)+h e_j),
$$
suppressing time on the right. Integrating over the factor
gives total mass one on the right after removing the exponential,
for the price shift by conditional normalization and for the
factor shift by translation. Each scaled score component is
therefore sub-Gaussian. Integrating the tail and applying
Cauchy-Schwarz gives $\sup_{t,x} R(e^{\eta S})<\infty$ for
small fixed $\eta$. No mixed second derivative bound is used.

For instance a mixture of Gaussian conditional profiles with
price-independent weights, component means affine in price with
uniformly bounded slopes, and price-independent variances at least
$c t$ satisfies these bounds. Each component does, and log of
a positive sum preserves the common semiconvexity by Hölder.
This is a profile check, not an assertion about the actual
conditional laws produced by the nonlinear model.

### Local spatial integrals with a Fisher remainder

At fixed $(t,x)$ use the scaled factor coordinate $w=y/\sqrt t$
and transport all measures and the function $S$ to that coordinate.
Suppose $S\le S_0+S_1$ with nonnegative terms. Put
$M_j=\int_j^{j+1} S_1(w)\,dw$ and let $M(w)=M_j$ on this cell.
For any $\epsilon>0$ it suffices to check (2) with
$$
 B=\frac{2}{\eta}\log R\left(
  \exp\{\eta(S_0+M+C_\epsilon' M^2)\}\right)
$$
for some $\eta>0$ and sufficiently large $C_\epsilon'$.
Indeed with $f=\sqrt{d\mu/dw}$ the cell inequality
$\sup f^2\le\int f^2+2\|f\|_2\|f'\|_2$
gives for arbitrary small $\theta>0$
$$
 \mu(S)\le\mu(S_0+M+\theta^{-1}M^2)+\theta\int |f'|^2 .
$$
The last integral is at most half the scaled relative Fisher
integral plus $\mu(S)/2$, by expanding the log derivative of
the density. Absorb for $\theta\le1$ and apply the entropy
inequality to the first expectation, taking $\theta\le\epsilon$.
For unbounded scores first use the cell argument on finite
unions of cells, absorbing the score integral on those same
cells, and pass by monotone convergence. This test permits
localized spikes of $S_1$ without testing their pointwise
exponential size. It uses no derivative of a competing density
as a hypothesis on the model coefficients.

None of these sufficient reference tests has been derived from
(H), (L), (C) alone. Unbounded and degenerate joint models are
not covered. This argument is analytical and not Lean-certified.

[Local Gaussian tilting](LOCAL_GAUSSIAN_TILT.md) replaces the logarithmic moment uplift by a sufficiently large exponential parameter using polynomial score moments.
