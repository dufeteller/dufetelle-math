# Positive-time continuation without conditional concentration

Use the bounded elliptic SDE of [full gap entrance](FULL_GAP_CONDITIONAL_CONCENTRATION.md)
with common price density and $|\rho|\le r<1$. On a closed positive
strip assume smooth positive densities and justified relative entropy
chain rule, boundary cancellations and differentiations below, with
finite absolutely continuous relative entropy. Suppose at the left
endpoint the joint laws agree. The following sufficient continuation
test has no dispersion smallness condition.

Write $p_i=q\pi_i$, $n_i=\pi_i(V)$, $\mu_i=V\pi_i/n_i$,
$A=aV/n_1$, $A_2=aV/n_2$, $\lambda=n_1/n_2$ and
$B=s\sqrt A$, $B_2=s\sqrt{A_2}$.
Let $M$ be one plus the sum of conditional second moments under
**both** $\pi_i$ of the following functions:
$$
 \partial_x\log\pi_2,\quad \partial_x\log(V\pi_2),\quad
 1+\partial_x\log(A_2p_2),\quad
 \partial_x\log(B_2p_2),\quad
 \partial_y\log p_2,\quad\partial_y\log B_2.
$$
Assume $\int q\exp(M/j(t))dx$ uniformly bounded for a positive
strip-integrable $j$. This permits quadratic price growth on strips
with Gaussian price tails. We do not infer it from the existence theorem.

## 1. Center the price flux exactly

Let $z=\partial_x\log(p_1/p_2)$, $v=\partial_y\log(p_1/p_2)$,
$u=\mu_1(z)$, and $d^2=\int(\pi_1-\pi_2)^2/(\pi_1+\pi_2)\,dy$.
Direct differentiation gives
$$
 \partial_x\log\lambda=u+e,\qquad
 e=(\mu_1-\mu_2)(\partial_x\log(V\pi_2)).
$$
Bounded contrast and Cauchy–Schwarz imply
$|e|\le K d\sqrt M$, $|1-\lambda|+|1-\sqrt\lambda|\le Kd$.
Indeed split the difference of normalized measures at $n_1$
and use $|(\pi_1-\pi_2)(f)|\le d\sqrt{(\pi_1+\pi_2)(f^2)}$.
Also $\pi_1(z)=-(\pi_1-\pi_2)(\partial_x\log\pi_2)$, hence
$$
 |u|\le K(\sqrt P+d\sqrt M),\qquad
 P=\pi_1(A(z-u)^2),\quad F=\pi_1(s^2v^2).
$$

For $E=\int p_1\log(p_1/p_2)$, the derivative $2E'$ equals
minus the price integral against $q$ of
$$
 \pi_1\left(
 A z[z-u-e+(1-\lambda)(1+\partial_x\log(A_2p_2))]
 +s^2v^2
 +2\rho B v[z-(u+e)/2+(1-\sqrt\lambda)\partial_x\log(B_2p_2)]
 \right).
$$
Indeed testing the two equations by $1+\log(p_1/p_2)$ and
$-p_1/p_2$ subtracts the reference flux times $p_1/p_2$.
For the price part use
$(\partial_x+1)(Ap_1)-(p_1/p_2)(\partial_x+1)(A_2p_2)$.
For the mixed part integrate first in $y$, then use the same
subtraction with $\partial_x$ and $B,B_2$. The common factor drift
cancels. The leading price term is exactly $P$ since $\pi_1(A(z-u))=0$.

## 2. The remaining mixed mean is lower order

Write $z-u/2=(z-u)+u/2$. The centered mixed product costs at most
$2r\sqrt{PF}$. Crucially the uncentered part obeys
$$
 \pi_1(Bv)=-(\pi_1-\pi_2)(\partial_y B+B\partial_y\log p_2).
$$
This is integration by parts in $y$ and uses
$\partial_y\log B=\partial_y\log B_2$ since the means depend
only on price and time. Thus $|\pi_1(Bv)|\le Kd\sqrt M$.
It follows that the cost of the mixed mean is bounded by
$K(\sqrt P+d\sqrt M)d\sqrt M$. All remaining errors by conditional
Cauchy–Schwarz cost at most $K(\sqrt P+\sqrt F+d\sqrt M)d\sqrt M$.
Consequently
$$
 2E'+(1-r)\int q(P+F)dx/2\le K_r\int q M d^2dx.
$$
No smallness of the contrast, conditional dispersion or score
envelope has been used.

## 3. Closure and gluing

We have $d^2\le2$ and $\int qd^2\le2E$ directly by $(t-1)^2/(t+1)\le2(t\log t-t+1)$ for $t>0$
(the latter follows by comparing second derivatives).

For $b=\int qd^2>0$ Jensen with density $qd^2/b$ gives
$\int qMd^2\le j b\log(2\int q e^{M/j}/b)$.
The Osgood argument therefore propagates equality across the strip.

If the full-gap entrance assumptions hold only on $(0,t_*]$ and
these continuation inputs hold on positive strips, apply the result
from any date strictly inside that entrance interval up to $T$.
The earlier fixed-mean linear restart then yields equality on path
space. This still requires additional regularity and score estimates.
No Lean certification is claimed.
