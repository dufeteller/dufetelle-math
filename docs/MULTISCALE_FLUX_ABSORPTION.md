# Multiscale absorption of the centered Gaussian flux defect

Use the assumptions of [centered Gaussian flux](CENTERED_GAUSSIAN_FLUX.md).
Fix $0<r_0\le1$, $r_j=2^{-j}r_0$, and an integrable positive
price weight $W$ with $\operatorname{Lip}(\log W)\le1/r_0$.
For example take $W(l)=\exp(-\sqrt{1+((l-l_0)/w)^2})$ with
$w\ge r_0$. Use the abbreviations
$$
 F_j=\sqrt{P_{r_j} f},\qquad
 A_j=\iint W|\nabla F_j|^2,\qquad
 E_j=\int W\mathcal E_{r_j},\qquad
 Q_j=\int W\mathcal D_{r_j}.
$$
All estimates below also hold after integration over a common
time interval with fixed scales and admissible weights.
For $3/4\le\lambda<1$ one has
$$
 \sum_{j\ge0}\lambda^j E_j
 \le C(1-\lambda)\sum_{j\ge0}\lambda^j A_j . \tag{1}
$$
In particular whenever the right-hand energy series is finite,
choosing $\lambda$ sufficiently close to one solely from coefficient
bounds yields
$$
 (1-\lambda)\sum_{j\ge0}\lambda^j Q_j
 \ge c(1-\lambda)\sum_{j\ge0}\lambda^j A_j-K\int W. \tag{2}
$$
No small oscillation of the moment or fixed Hölder modulus occurs.
The estimate controls the coarsest Fisher energy as well since the
chosen $1-\lambda$ is fixed. It is an estimate for the principal
flux only.

## 1. Weighted translations

Write $\|U\|_W^2=\iint W(l)|U(l,z)|^2dl\,dz$ and
$F=\sqrt f$. Translation by $(h,k)$ has squared norm cost factor
at most $e^{|h|/r_0}$. For $G(l)$ valued in a Hilbert space
with $\|G(l)\|\le1$, the following estimate holds:
$$
 \sum_{j\ge0}r_j^{-2}\int W(l)
  E_{a,b}\|G(l-r_j a)-G(l-r_j b)\|^4\,a^2 dl
 \le C\int W\|G'\|^2 . \tag{3}
$$
Here $a,b$ are independent standard normals; the expectation
includes the factor $a^2$.

To see this, fix $a,b$ and translate the first endpoint to $l$,
paying at most $e^{|a|}$. Put $L=|a-b|$.
For indices with $r_j L\le r_0$ the difference is bounded by
$\min(2,2r_j L\,M_{\rm loc}\|G'\|(l))$, where the centered
maximal operator uses radii at most $r_0$. The geometric sum
of $r_j^{-2}\min(2,r_j x)^4$ is at most $C x^2$ by splitting
at $r_j x=1$. The local maximal operator is bounded on $L^2(W)$:
partition into intervals of length $r_0$, apply the ordinary
maximal theorem on each tripled interval and use weight comparability
there and bounded overlap. For the other indices use the fourth
power bounded by four times the square, then the fundamental
theorem along the segment. Each costs at most
$4 L^2 e^L\int W\|G'\|^2$ before the first translation cost.
There are at most $1+\log_2^+L$ such indices for $L>0$.
All factors are integrable against $a^2$ times the Gaussian pair
law, proving (3).

## 2. A bound on every partial sum

By convexity of squared Hellinger distance in its second law,
contraction under the common factor convolution, and Jensen,
the fourth-power estimate of the parent note gives
$$
 E_j\le C r_j^{-2}\int W(l)
 E_{a,b}\left[a^2\|F(l-r_j a,\cdot)-F(l-r_j b,\cdot)\|_2^4\right]dl .
$$
For all $j\le n$ insert $F_n$ at both endpoints. Its slice
norm is one by conditional normalization. The fourth powers
of the two errors are bounded by four times their squares.
Using the weighted translation bound and (3) for $F_n$ gives
$$
 \sum_{j=0}^n E_j\le C A_n+C r_n^{-2}\|F-F_n\|_W^2 . \tag{4}
$$
This estimate has no factor growing with the number of scales.

The Gaussian semigroup and reverse triangle inequality give
$$
 \|F_k-F_{k+1}\|_W^2
 \le E_\xi\|F_{k+1}(\cdot+\xi)-F_{k+1}\|_W^2
 \le C r_k^2 A_{k+1},
$$
where the covariance of $\xi$ is $3r_k^2 I_2/4$.
For the last inequality use the fundamental theorem and
$E[|\xi|^2 e^{|\xi_1|/r_0}]\le C r_k^2$.
The Gaussian approximations converge to $f$ in weighted $L^1$
by translation continuity and the same weight bound, so their
roots converge in weighted $L^2$. Telescoping and Cauchy–Schwarz
with geometric weights in (4) yield
$$
 \sum_{j=0}^n E_j
 \le C A_n+C\sum_{k\ge n}2^{-(k-n)} A_{k+1}. \tag{5}
$$

## 3. Absorption

Multiply (5) by $(1-\lambda)\lambda^n$ and sum over $n$.
On the left Tonelli gives exactly the series in (1).
On the right use
$\sum_{n=0}^k\lambda^n2^{-(k-n)}\le3\lambda^k$
for $\lambda\ge3/4$. This proves (1), including as a nonnegative
series inequality. In the finite energy case insert (1) into the
parent lower bound $Q_j\ge4c_0 A_j-K_0(\int W+E_j)$.
Choose $C K_0(1-\lambda)\le2c_0$ to obtain (2).
Absolute convergence of the flux series then follows from the
same centered decomposition and Young's inequality.

For example finiteness holds if $\iint W|\nabla\sqrt f|^2$ is
finite, by convolution Cauchy–Schwarz and the translation bound.
Only finiteness is used, not its magnitude. Alternatively one can
impose finiteness of the weaker series itself. One cannot subtract
two divergent series. In applications with a time integral the
finiteness check can be made on that integral.

The remaining task is to estimate the weighted sum of the temporal,
cutoff and marginal terms of the full equation at these same scales.
In particular (2) does not bound $Q_j$ from above or prove the
single-resolution Fisher criterion. It is not a proof under the
existence hypotheses and no Lean check is claimed.
