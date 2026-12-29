# A symmetric conditional entropy and the sign of price curvature

This is an alternative arbitrary-contrast estimate for zero correlation.
It requires additional conditional score, trace and scalar inputs.
Use the SDE of the vector tail theorem with state-dependent factor
volatility as in [linear restart](LOG_CONTRAST_DOUBLE_TAIL.md), common
price density $q$, and $0<v_-\le V(t,x,y)\le v_+$ uniformly Lipschitz
in $y$. No monotone shape is required. Assume positive smooth densities
on positive strips with the chain rules, integrals and boundary
cancellations below justified, and vanishing initial integrated
Jensen–Shannon divergence. This trace is a separate assumption.

Write $p=(p_1+p_2)/2=q\pi$, $h=(p_1-p_2)/(2p)$,
$\mu=V\pi/\pi(V)$, $m=\mu(h)$, $H^2=\pi(h^2)$.
Here $\pi,\mu$ denote conditional probabilities. Thus $\pi(h)=0$,
$|m|\le m_*<1$ by the contrast bound. Define
$$
 S^2=\pi(|\partial_x\log\pi|^2)+\mu(|\partial_x\log\mu|^2),
 \quad Q=aq,\quad l=1+\partial_x\log Q,\quad
 D=\partial_x(Ql)/Q,\quad b_V^2=\pi((V/\pi(V)-1)^2).
$$
Assume for constants $c>0$ and nonnegative integrable $k,j$
$$
 D\ge c l^2-k(t),\qquad S^2+k(t)b_V^2\le j(t).
$$
These are substantive restrictions on the two laws and target.

## Exact entropy derivative

Take $\phi(h)=((1+h)\log(1+h)+(1-h)\log(1-h))/2$,
$E=\int p\phi(h)$, so $\phi''=1/(1-h^2)$ and
$E\ge\int q H^2/2$. The average and half-difference of the price
variance fluxes are $F=Q\mu(1-mh)/(1-m^2)$ and
$G=Q\mu(h-m)/(1-m^2)$, with $\mu$ here a density.
Differentiating the perspective $p\phi(h)$ tests the average
equation by $\phi-h\phi'$ and the difference by $\phi'$.
The common factor generator contributes
$-\int p s^2\phi'' h_y^2/2$. The price contribution to $2E'$ is
$-\int\phi''h_x[(\partial_x+1)G-h(\partial_x+1)F]$.
Put $z=h_x$, $u=\mu(z)$, $e=m_x-u=\mu(h\,\partial_x\log\mu)$,
$C=(1+m^2)/(1-m^2)$ and $A(h)=(1+mh)/(1-h^2)$.
Expansion gives exactly
$$
 \int\frac Q{1-m^2}
 \left[-\mathcal D+C e u+m\mu(z\,\partial_x\log\mu)+ml u\right]dx,
 \qquad \mathcal D=\mu(Az^2)-C u^2.
$$

## Coercivity modulo the mean

For $f=1/A$, $f(m)=1/C$ and
$f''(h)=-2(1-m^2)/(1+mh)^3$ with $m$ held fixed.
Thus $f(m)-\mu(f)\ge c_0\mathrm{Var}_\mu(h)$.
Completing the square gives
$$
 \mathcal D=\mu(A(z-Cuf)^2)+C^2u^2(f(m)-\mu(f)).
$$
Since $A$ is bounded below and $f$ uniformly Lipschitz,
$\mu((z-u)^2)\le K\mathcal D$ by subtracting $Cuf(m)=u$.
Differentiating $\pi(h)=0$ now gives
$|u|\le K\sqrt{\mathcal D}+SH$ by equivalence of $\pi,\mu$.
Also $|e|\le KSH$, $|m|\le b_V H$, and the score of $\mu$ has
zero mean. Consequently the two terms $Ceu+m\mu(z\,\partial_x\log\mu)$
cost at most $\mathcal D/2+KS^2 H^2$.

## Keep the signed scalar term

Replace $u$ by $m_x-e$ in the last term **before** estimating it.
For $P(m)=-\log(1-m^2)/2$ its first part is
$$
 \int Ql\,\partial_x P(m)=-\int QD P(m).
$$
Since $m^2/2\le P(m)\le K m^2$, the curvature assumption absorbs
the remaining $|lme|/(1-m^2)$ by Young, leaving at most
$K\int Q(S^2+k b_V^2)H^2$. Thus $E'\le K j E$.
The trace gives equality at each date and the fixed-mean linear
restart in the linked proof gives path uniqueness.

For constant $a$, point price start and its scalar Gaussian,
$D=l^2-l-1/(at)\ge l^2/2-1/2-1/(at)$.
Thus the adverse singular coefficient is multiplied by conditional
relative variance. For example it suffices that $S^2$ have an
integrable spatial envelope and $\sup_x b_V^2=O(t^\eta)$ near
zero for any $\eta>0$. No such uniform estimates or entropy trace
are inferred from (H), (L), (C). The calculation is analytical.
