# One integrated upper-tail test on the Fokker–Planck residual

Keep the bounded elliptic framework, full (H), matched finite labels,
mixed trace, scaled density power, strip comparison and reference flux
identity of [the local flux calculation](REFERENCE_FLUX_GRID.md).
Replace all its cutoff and factor weight tests by
$$
 M_*=\operatorname{ess\,sup}_{0<t<t_*}
 \iint r(t,x,y)\exp\{\lambda t\mathcal B(t,x,y)\}\,dx\,dy<\infty .
 \tag{1}
$$
Here $r$ is the reference joint density, the combined residual
$\mathcal B$ of (1) there is locally integrable on the factor
sections and its identity (2) holds there. One sufficiently large
structural $\lambda$ suffices. No uniformity of $M_*$ in $\lambda$
is needed. The sign matters. Only the upper tail is tested.

Then the original one-time and path laws agree. This assertion
does not give (1) from (H), (L), (C).

## Localizing a moment under the reference density

At fixed $(t,x)$ let $w=y/\sqrt t$, write $\rho$ for the scaled
conditional density of the reference $R$, and set
$$
 B=t\mathcal B,\quad S=t|\nabla_{x,y}\log R_{\rm original}|^2,
 \quad M=1+R(e^{\lambda B}),\quad
 G(w)=1+\lambda^{-1}(\log M+\log^-(\rho(w))) .
$$
Here $\log^- a=\max(0,-\log a)$ and all functions of the
factor are transported to $w$. Take $\lambda\ge1$. Constants
below do not depend on $\lambda$ or $M_*$ unless indicated.
We have $|(\log\rho)'|^2\le S$ and
$B=\partial_w j+Q$ with $|j|\le C\sqrt S$ and $Q\ge cS$,
by the flux identity.

Fix $z$, $0<h\le1$ and a smooth cutoff $\psi(w)=\chi((w-z)/h)$
equal to one on the inner interval of radius $h$, nonincreasing
in distance and supported at radius $2h$. Put $I=\int\psi^2 S$,
$m=\int\psi^2\asymp h$, with Lebesgue integrals. Testing the
identity and absorbing the derivative error gives
$$
 I\le C/h+C\int\psi^2 B .
$$
Jensen for the probability $\psi^2/m$ applied to
$\rho e^{\lambda B}$ gives
$$
 \lambda\int\psi^2 B\le m\log(M/m)-\int\psi^2\log\rho .
$$
For each $w$ in the support,
$\psi(w)|\log\rho(w)-\log\rho(z)|\le\sqrt{2h I}$
by monotonicity of the cutoff on the segment to $z$ and
Cauchy-Schwarz. Thus the last negative integral is at most
$m\log^-\rho(z)+C h^{3/2}\sqrt I$. Young's inequality and
$h\log(1/h)\le C/h$ yield
$$
 \int_{z-h}^{z+h}S\,dw\le C(1/h+hG(z)).
 \tag{2}
$$
In particular at $h=G(z)^{-1/2}$ the bound is $C/h$.

## Absorbing the interval fluctuations

Tile both rays from zero by intervals of length $\theta h$ with
$h$ chosen at the starting endpoint of each step. The positive
continuous density makes $G$ locally bounded. On a cell the
oscillation of $\log\rho$ is at most $C\sqrt\theta$ by (2).
For small fixed $\theta$ the density ratio is at most two and
$G(z)\le2G(w)$ throughout the cell. As in
[conditional score averages](CONDITIONAL_SCORE_CELLS.md),
$m_I\le C G(w)/\theta$ and $L_I\le C\theta$ for the cell
mean and resistance cost. We use $I$ here as a cell index.
Choosing $\theta$ structurally small gives
$$
 R(S)\le C R(G),\qquad P(S)\le C P(G)+\ell I_P/2
$$
for the competing section $P$, where $I_P$ is the scaled
relative factor Fisher integral and $\ell$ is small enough
for the absorption in [logarithmic time comparison](LOG_TIME_FLUX.md).
No bound on the worst section was used.

## Integrated exponential cost and entropy transfer

Let $d_t$ be distance to the nearest scaled starting label.
For a fixed small $a>0$, bounded factor characteristics give
$\int q R(e^{a d_t^2})\le C$. Also
$$
 \int q R(\rho^{-1/2})=\int q\int\sqrt\rho\,dw
 \le \left(\int q R(e^{a d_t^2})\right)^{1/2}
      \left(\int e^{-a d_t^2}dw\right)^{1/2}\le C
$$
by finiteness of the label set. With $L=\lambda/4$ this and
Cauchy-Schwarz give
$$
 \int q R(e^{L(G-1)})\le C(1+M_*)^{1/2}=:N .
$$
Increase $N$ to at least one. In particular differentiation of
$n=R(V)$ and Jensen give a positive exponential price moment
of $t|n_x|^2$ since $t|n_x|^2\le C(1+R(G))$.
The forward argument of logarithmic time comparison gives
$y=1+\log(1/E)\ge c' t^{-1/13}$ near zero if the entropy
is positive somewhere.

Write $F=\mathrm{KL}(P\Vert R)$ and
$D(x)=\log R(e^{L(G-1)})$. Conditional entropy transfer gives
$(P+R)(G)\le 2+(F+2D)/L$. Since $H^2\le\min(F,2)$,
$\int q H^2F\le2E$. Jensen under $qH^2/E$, completed at zero,
gives $\int q H^2 D\le E\log(1+2N/E)$.
After absorbing $\ell I_P/2$ as above the backward inequality is
$$
 -y'\le C_N/t+\frac{C_*}{\lambda t}y+
          C b(t)(1+t^{1/4}y^{1/4}),
$$
where $b$ is integrable and $C_*$ is independent of the moment
size and parameter. Divide by $y$ and integrate backwards. The
forward bound makes every term integrable except $C_*/(\lambda t)$.
For $\lambda>13C_*$ this contradicts the lower bound on
$\log y$. Strip identification and continuity finish the argument.

The gain is removal of the uniform family of local tests in favor
of an integrated one-sided exponential moment under one law.
Controlling that moment directly from the evolution remains an
additional task. In particular the calculation does not justify
exponentiating an arbitrary distributional residual. This proof
is analytical and has not been verified by Lean.

[Separate factor and price exponents](MIXED_RESIDUAL_MOMENTS.md) allow an arbitrarily small conditional exponent and include an explicit nonconstant calibrated example.
