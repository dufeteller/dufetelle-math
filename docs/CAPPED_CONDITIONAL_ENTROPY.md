# Capping the conditional cost removes both joint Gaussian envelopes

Use the bounded elliptic joint point SDE and strip entropy identities
of [conditional entropy in the wings](CONDITIONAL_ENTROPY_WINGS.md).
Keep bounded first spatial derivatives of $a,V,s$ and
$\sqrt t|\nabla\log p_2|\le C(1+|X|+|Y|)$ for the rescaled price
and factor there. There are **no joint Gaussian density bounds**.
Write $\pi_i$ for the conditional laws and put
$$
 L_2=1+X^2+\pi_2(Y^2),\quad L=L_2+\pi_1(Y^2),\quad
 B=\log(e+L).
$$
Assume only the following centered concentration on the reference:
$$
 \pi_2\exp\left(\frac{\delta |Y-\pi_2Y|^2}{\log(e+L_2)}\right)\le C .
$$
Then the joint path laws agree for any fixed correlation gap.
The logarithmic loss compared to uniform conditional concentration
will cost a second logarithm in the final integral criterion.

## 1. A random spatial envelope with uniform exponential moments

Bounded drift and diffusion give uniform small exponential moments
of $X^2,Y^2$ under each law by the exponential martingale tail
bound for a martingale with bracket bounded by a constant times $t$.
By conditional Jensen and Hölder, $\int q e^{cL}\le C$ uniformly
for some $c>0$. This does not bound the conditional entropy
$H=\mathrm{KL}(\pi_1\mid\pi_2)$ pointwise. Instead put
$N=\min(H,L)$ and $Z_0=|Y-\pi_2Y|$.

The parent estimates on the score $S=\partial_x\log\pi_2$ and
$M$ still give $\sqrt t|S|\le C(\sqrt L+Z_0)$ and $M\le CL/t$.
For the latter use $|\partial_x n_2|\le C(1+\sqrt{L/t})$
from bounded $V$ and the score. For the sharper bound needed on
$w=V/n_2$ use Lipschitz continuity in the factor and concentration:
$$
 |w-1|\le C\sqrt t(Z_0+\sqrt B),\qquad
 |w_x|\le C\sqrt{BL}.
$$
Indeed the conditional variance of $V$ under $\pi_2$ is at most
$CtB$, and Cauchy–Schwarz on the differentiated mean suffices.

## 2. Cap the estimate before integrating over price

Let $b^2=(\pi_1+\pi_2)((w-1)^2)$. The two independent estimates
$\pi_1 Z_0^2\le C B(1+H)$ by entropy duality and
$\pi_1 Z_0^2\le C L$ by definition imply
$b^2\le Ct B(1+N)$. Thus $b^2 M d^2\le C L B N$ because
$d^2\le2\min(1,H)$.

For $G=(\pi_1-\pi_2)(w_x+(w-1)S)$ the first term is bounded by
$C\sqrt{BLN}$ by Pinsker and the trivial variation bound.
The second integrand $U=(w-1)S$ satisfies
$|U|\le C(Z_0+\sqrt B)(Z_0+\sqrt L)$.
For $H\le1$, $U/\sqrt{BL}$ has a uniform small absolute exponential
moment under $\pi_2$, since $B/L$ is bounded. The centered exponential
argument in the parent note gives cost at most $C\sqrt{BLH}$.
For $H>1$ put $J=(\pi_1+\pi_2)(Z_0^2+B)$. Then
$J\le C\min(L,BN)$, and direct integration costs at most
$C(J+\sqrt{LJ})\le C'\sqrt{LBN}$. Hence $G^2\le CLBN$ everywhere.

Use exactly the two local algebraic bounds in the parent note.
The centered one on $b\ge\epsilon$ costs $KMd^2$, bounded by
$K_\epsilon LBN$. The uncentered one on $b<\epsilon$ costs
$K(G^2+b^2Md^2)$. Therefore
$$
 2E'+c_*D\le K\int q L B N,\qquad E=\int q H.
$$
No exponential integrability of $H$ was used.

## 3. Entrance and the second logarithm

Since $N\le L$, the right side is uniformly bounded. The reference
factor score meets the hypothesis of [one-score entrance](ONE_SCORE_ENTROPY_TRACE.md).
Its backward entropy bound and conditional trace proof thus give
a sequence with $E\to0$, without assuming a bound on $E$ at zero.
For $R\ge1$ split at $L=R$ to obtain
$$
 \int q LBN\le R\log(e+R)E+C e^{-c'R}.
$$
With $R=1+(1/c')\log^+(1/E)$ the cost near zero is at most
$C E(1+\log(1/E))\log(e+\log(1/E))$. The reciprocal has divergent
integral at zero by substitution $u=1+\log(1/E)$.
Osgood from the sequence gives equality at every date and the
fixed-mean linear restart yields path uniqueness.

The score bound and conditional concentration are additional inputs.
Unconditional sub-Gaussian tails alone do not supply the latter.
No extension to unbounded contrast or degenerate factors is claimed.
The argument has not been checked in Lean.
