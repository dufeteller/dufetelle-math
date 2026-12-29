# Conditional entropy compensates for separation in the wings

Use the bounded elliptic joint point SDE, common price density,
two-sided joint Gaussian estimates and strip identities of
[weighted entrance](WEIGHTED_ENTROPY_ENTRANCE.md), with any fixed
correlation gap. Replace its exponential test on the two-law potential
by the following reference assumptions. Let
$X=(x-x_0)/\sqrt t$, $Y=(y-y_0)/\sqrt t$, $L=1+X^2$.
Assume bounded first spatial derivatives of $a,V,s$ and
$$
 \sqrt t\,|\nabla\log p_2|\le C(1+|X|+|Y|),\qquad
 \pi_2\exp(\delta |Y-\pi_2Y|^2)\le C
$$
for fixed positive constants. Then nonlinear path uniqueness holds.
Only the reference conditional law needs the centered concentration
bound. No assumption matches the two conditional centers.

## 1. Preliminary bounds

Write $H=\mathrm{KL}(\pi_1\mid\pi_2)$ at a given price and
$E=\int qH$. The Gaussian bounds imply
$$
 \pi_i(Y^2)\le CL,\qquad 0\le H\le CL .
$$
Indeed the conditional tail is at most $C\exp(C L-c u^2)$ beyond
$|Y|>u$, by dividing by the scalar marginal lower bound. Integrate
the minimum with one, then use the joint log ratio bound.
The conditional score $S=\partial_x\log\pi_2$ satisfies
$\sqrt t |S|\le C(\sqrt L+|Y-\pi_2Y|)$ by subtracting the
conditional expectation of the joint score.

With the notation of [centered continuation](CENTERED_ENTROPY_CONTINUATION.md),
$|\partial_x n_2|\le C\sqrt L$ follows from
$\partial_x n_2=\pi_2(V_x)+\pi_2((V-n_2)S)$ and the conditional
variance bound $\pi_2((V-n_2)^2)\le Ct$ by Lipschitz continuity.
Consequently its reference potential $M\le CL/t$.
For $w=V/n_2$ we have $|w_x|\le C\sqrt L$ and
$|w-1|\le C\sqrt t(1+|Y-\pi_2Y|)$.

## 2. Use the signed discrepancy before squaring

Set $b^2=(\pi_1+\pi_2)((w-1)^2)$. Entropy duality applied to
the centered square gives $b^2\le Ct(1+H)$. Thus
$$
 b^2 M d^2\le CL H
$$
because triangular discrimination $d^2\le2\min(1,H)$.
The remaining derivative error is
$G=(\pi_1-\pi_2)(w_x+(w-1)S)$. We claim $G^2\le C LH$.

Indeed the bounded term costs $C\sqrt{LH}$ by Pinsker.
For $U=(w-1)S$ and $Z_0=|Y-\pi_2Y|$,
$|U|\le C(1+Z_0)(\sqrt L+Z_0)$.
If $H\le1$, $U/\sqrt L$ has a uniform absolute exponential moment
under the reference. Taylor's inequality for the centered exponential
therefore gives $\log\pi_2 e^{s(U-\pi_2 U)/\sqrt L}\le C s^2$
for $|s|\le c$. Applying entropy duality to both signs with
$s=c\sqrt H$ yields the claim (zero entropy is immediate).
If $H>1$, use $\pi_1 Z_0^2\le C(1+H)$ from entropy duality and
$\pi_2 Z_0^2\le C$ directly. The cost is at most
$C(\sqrt{LH}+H)\le C'\sqrt{LH}$ by $H\le CL$.

## 3. A closed entropy estimate

On $b\ge\epsilon$ the centered estimate costs $K M d^2\le K_\epsilon LH$.
Elsewhere use the uncentered estimate of the weighted entrance note
with the exact derivative
$\partial_x\lambda=\pi_1((w-1)z)+G$.
Replacing $dJ$ there by $|G|$ gives after absorption a cost
$K(G^2+b^2 M d^2)\le K' LH$. Hence
$$
 2E'+cD\le K\int q LH\,dx .
$$
The right side is uniformly bounded since $H\le CL$ and the
rescaled price has a Gaussian upper bound. The parent Gaussian
trace proof gives a sequence with $E\to0$. For closure, split at
$L=R\ge1$. The integral is at most $RE+C e^{-c'R}$ by the
same Gaussian bound. Choosing $R=1+(1/c')\log^+(1/E)$ gives
Osgood closure, followed by the fixed-mean restart.

The argument does not derive the reference concentration, Gaussian
bounds or log derivative estimate from (H), (L), (C). In particular
conditional concentration around a price-dependent center does not
follow just from two-sided joint Gaussian bounds with different
exponents. No Lean verification is claimed.
