# A single relative entropy estimate through the initial date

Use the bounded elliptic SDE and strip identities of
[centered continuation](CENTERED_ENTROPY_CONTINUATION.md), with
joint deterministic start and any fixed $r<1$. Keep its notation
$M,A,B,\lambda,z,v,d,P,F$. Replace the exponential bound on $M$
by the following test. Write $\Sigma=\pi_1+\pi_2$,
$w=V/n_2$ and
$$
 b^2=\Sigma((w-1)^2),\quad
 J^2=\Sigma((\partial_x w+(w-1)\partial_x\log\pi_2)^2),
 \qquad W=b^2 M+J^2 .
$$
Suppose $\int q\exp(W/j(t))dx$ is uniformly bounded with positive
$j\in L^1(0,T)$. No pointwise upper threshold on $b$ is imposed.
For the trace assume two-sided joint Gaussian bounds near zero
about the common start, with possibly different constants for the
two laws. Then the laws agree on path space.

## 1. Pointwise choice between two estimates

Set $Z=\pi_1(Az^2)$. The parent calculation before price integration
bounds the integrand of $2E'$ divided by $q$ by
$-c(P+F)+K M d^2$. Since $Z=P+a u^2\le K(P+M d^2)$, this is
at most $-c'(Z+F)+K' M d^2$. On $b\ge\epsilon$ this suffices
with $M$ replaced by $\epsilon^{-2}W$.

On the complementary region retain the **uncentered** squares.
The identity $\lambda-1=(\pi_1-\pi_2)(w-1)$ gives
$$
 |\lambda-1|\le bd,\qquad
 \partial_x\lambda=\pi_1((w-1)z)
 +(\pi_1-\pi_2)(\partial_x w+(w-1)\partial_x\log\pi_2).
$$
Thus $|\partial_x\log\lambda|\le K(b\sqrt Z+dJ)$.
In the exact derivative formula of the parent note keep
$Z+F+2\rho\pi_1(Bvz)$ together. This is at least
$(1-r)(Z+F)$ since $B=s\sqrt A$. The terms involving
$u+e=\partial_x\log\lambda$ and the reference flux scores have
absolute value bounded by
$$
 K(\sqrt Z+\sqrt F)(b\sqrt Z+dJ+bd\sqrt M).
$$
Choose $\epsilon$ small in terms of the fixed constants, then apply
Young. Both regions therefore give the same integrated estimate
$$
 2E'+c_*\int q(Z+F)dx\le K_*\int q Wd^2dx .
$$
No cutoff is differentiated. The two bounds are applied to the
same local expression after the global entropy integrations by parts.

## 2. Relative entropy trace

In joint coordinates rescaled by $\sqrt t$ around the start, let
$f_i^t$ be the rescaled densities and $g_t=\log(f_1^t/f_2^t)$.
The Gaussian assumption gives uniformly
$$
 |g_t(\xi)|\le K(1+|\xi|^2),\qquad
 f_i^t(\xi)\le K e^{-c|\xi|^2}.
$$
In particular $E$ stays bounded. The right side of the preceding
estimate is integrable by Jensen and $d^2\le2$. Strip integration
gives a sequence of dates tending to zero with
$t\int q(Z+F)dx\to0$. By ellipticity this controls
$\int f_1^t|\nabla_\xi g_t|^2d\xi$ up to a constant.
The central lower bound and Poincaré on every fixed ball now give
a subsequence converging locally in $L^2$ and almost everywhere
to a single constant $c_0$ (extract the bounded unit ball averages,
then compare larger ball averages on the unit ball).
On compact sets $f_1^t-e^{c_0}f_2^t$ tends to zero in $L^1$
by the ratio convergence and local bounds. Uniform Gaussian tails
and normalization force $e^{c_0}=1$. Dominated convergence of
$f_1^t g_t$ gives $E(t_n)\to0$. The parent Osgood estimate with
$W$ in place of $M$ and the fixed-mean restart finish the proof.

## 3. What this removes and what it still costs

For example if $b^2\le Ct$ and $J^2+tM$ has the required averaged
exponential bound near zero, no separate entrance argument is needed.
More generally high dispersion is permitted on any region where
the weighted exponential test holds. This does not show that
two-sided Gaussian bounds alone imply the test. Nor have the joint
bounds, strip identities or weighted score test been obtained under
(H), (L), (C). No Lean certification is claimed.
