# Automatic entropy entrance, spatial averaging and a mixed flux

Use the notation, strip justifications and bounded elliptic SDE of
[symmetric price curvature](SYMMETRIC_PRICE_CURVATURE.md).
Assume bounded price volatility, point price start, and the common
initial factor law. Drop the entropy trace assumption. The autonomous
factor has the same marginal for both laws by its Lipschitz coefficients.

**Correction and weakening of the scalar hypotheses.** Allow
$k\ge0$ locally integrable away from zero in $D\ge c l^2-k(t)$.
In particular the Gaussian choice involving $1/t$ in the parent
note is not integrable at zero. Only the product with $b_V^2$
enters the estimate. Set
$$
 W=S^2+(1+k)b_V^2.
$$
For the correlated case add $b_V^2|\partial_x\log a|^2$ to $W$.
Assume for some positive $j\in L^1(0,T)$ and finite $M$
$$
 \int q(t,x)\exp(W(t,x)/j(t))dx\le M.
$$
This includes an integrable spatial envelope but permits unbounded
scores in space. Assume mixed strip integrations below when applicable.

## 1. Keep dissipation

With $Z=\int Q\mu(z^2/(1-h^2))dx$,
$Y=\int p s^2 h_y^2/(1-h^2)$ and $L=\int Q l^2m^2dx$,
the parent calculation at zero correlation gives
$$
 2E'+d_0(Z+L)+Y\le K\int q W H^2dx
$$
for some $d_0>0$. Indeed leave half of the favorable curvature term
when applying Young to $lme$. The retained $\mathcal D$ controls
$\mu(Az^2)=\mathcal D+C u^2$ up to a constant times $S^2H^2$
by the parent bound on $u$. Also $1+mh\ge1-m_*>0$.

## 2. Mixed term

For $d[W^{price},B]_t=\rho(t)dt$, set
$R=s\sqrt{q Q\pi\mu}$ (densities in the factor variable),
$A_0=((1+m)^{-1/2}+(1-m)^{-1/2})/2$ and
$B_0=((1+m)^{-1/2}-(1-m)^{-1/2})/2$.
The average and difference cross fluxes are $\rho R(A_0+B_0h)$
and $\rho R(B_0+A_0h)$. Integrate first in the factor variable
against the entropy tests. The extra contribution to $2E'$ is
$$
 -2\rho\int R h_y
 \left[(A_0-B_0h)\frac{z}{1-h^2}
       +B_0'(m)m_x+B_0\partial_x\log R\right].
$$
Here $|B_0|\le K|m|$ and the other coefficients are bounded.
Since $s$ is price-independent,
$$
 \partial_x\log R=l-1-\tfrac12\partial_x\log a+
 \tfrac12(\partial_x\log\pi+\partial_x\log\mu).
$$
Using $m_x=u+e$, $u^2\le\mu(z^2)$ and $e^2\le KS^2H^2$,
Cauchy–Schwarz bounds the absolute mixed contribution by
$$
 K|\rho|\sqrt Y\left(Z+L+\int q WH^2dx\right)^{1/2}.
$$
Thus for $\|\rho\|_\infty$ sufficiently small depending on the
bounds and $c$, a fixed positive fraction of all three dissipations
survives. This is conditional, especially since even the score of
a correlated Gaussian with joint point start can have squared size
$1/t$. The estimate does not establish the score assumption there.

## 3. A trace from the common factor marginal

Since $0\le E\le\log 2$ and $\int q W\le j\log M$, strip integration
gives $\int_0^T Z(t)dt<\infty$ without an initial entropy limit.
Let $g_x(y)=\pi(t,x,y)h(t,x,y)$ at a fixed date (subscript denotes
the price parameter). The common factor marginal gives
$\int q(x)g_x dx=0$. Moreover
$$
 \int q(x)\|\partial_x g_x\|_1^2dx\le K(Z+j\log M)
$$
by the product rule, conditional Cauchy–Schwarz and bounded contrast.
Choose $t_n\downarrow0$ with $t_n(Z+j)(t_n)\to0$.
For a direct proof assume the scalar central lower bound
$q_t(x)\ge c_A/\sqrt t$ on $I_A=\{|x-x_0|\le A\sqrt t\}$
for each fixed $A$ near zero, as for a two-sided scalar Gaussian
estimate. Then the oscillation of $g_x$ in factor $L^1$ on $I_A$
is at most
$$
 \left(\int_{I_A}q^{-1}dx\right)^{1/2}
 \left(\int q\|\partial_xg_x\|_1^2dx\right)^{1/2}
 \le K_A\sqrt{t(Z+j)}.
$$
Since $\|g_x\|_1\le1$, averaging pairwise differences against
$q\otimes q$ bounds $\int q\|g_x\|_1dx$ by this oscillation plus
$4q(I_A^c)$. The latter probability is $O(A^{-2})$ uniformly near
zero by the bounded price coefficients and Itô isometry. Take the
sequence limit then $A\to\infty$. Convexity gives
$\phi(h)\le(\log 2)|h|$, so $E(t_n)\to0$.

## 4. Osgood closure

Put $b=\int qH^2\le1$. Jensen with probability density $qH^2/b$
gives $\int q WH^2\le j b\log(M/b)$ for $b>0$, with zero cost at
zero. Since $b\le2E$, this gives $E'\le K j E\log(C/E)$ for a
sufficiently large fixed $C$. Integrate the scalar inequality from
$t_n$ (or regularize by $E+\epsilon$ at zeros). The divergence of
$\int_{0+}du/(u\log(C/u))$ forces $E=0$ at every positive date.
The fixed-mean restart of the double cumulative theorem gives path
uniqueness. This argument still requires the stated strip, scalar,
score and ellipticity inputs. It is not a proof under (H), (L), (C)
alone and has not been checked in Lean.
