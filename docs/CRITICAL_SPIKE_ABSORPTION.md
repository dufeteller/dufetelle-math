# Undamped critical spikes with arbitrary fixed amplitude

Use [weighted entropy entrance](WEIGHTED_ENTROPY_ENTRANCE.md),
including its trace assumptions or the [one-score alternative](ONE_SCORE_ENTROPY_TRACE.md).
Write $D=\int q(Z+F)$ for the relative dissipation there.
Suppose $W\le W_0+W_1$, with the original exponential test for $W_0$.
On an initial interval assume the following.

* The reference joint probability satisfies
$\operatorname{Ent}_{p_2}(g^2)\le C t\int p_2|\nabla g|^2$,
where $\operatorname{Ent}_p(u)=\int pu\log(u/\int pu)$.
* Condition (1) of [inverse density spikes](INVERSE_DENSITY_SPIKES.md)
holds to radius $c\sqrt t$.
* For $0<\gamma<1$, any measurable center $a_t$ and fixed finite $K$,
$$
 tW_1(t,x)\le K |(x-a_t)/\sqrt t|^{-\gamma},
 \qquad tW_1(t,\cdot)\longrightarrow0
 \text{ in }q_t\text{-probability}.
$$

Then nonlinear path uniqueness holds on that interval. To continue
beyond it assume any applicable positive-strip continuation inputs
from the preceding notes. No logarithmic damping or smallness of
$K$ is required. The convergence requirement concerns the actual
potential, not its singular upper bound.

## 1. Two absorptions

Set $h=\sqrt{p_1/p_2}-1$, $f=p_2h^2$, $b=\int f$.
The reference inequality gives
$\operatorname{Ent}_{p_2}(h^2)\le C'tD$ by ellipticity.
It also gives $b\le CtD$: indeed linearization at constants gives
Poincaré by Taylor expansion on bounded smooth functions and truncation,
and $\operatorname{Var}_{p_2}(h)=b-b^2/4\ge b/2$ since $b\le2$.
These applications use the weighted Sobolev extension by cutoff
and truncation, or may be included in the assumed inequality.

Let $U=tW_1$. For any fixed $N>0$, $\delta>0$, Jensen gives
$$
 \int f(U\wedge N)
 \le \delta\operatorname{Ent}_{p_2}(h^2)+
 \delta b\log\int q\exp((U\wedge N)/\delta).
$$
The logarithm tends to zero by boundedness and convergence in
probability. After dividing by $t$ the cost is arbitrarily small
relative to $D$ by choosing $\delta$ small then time small.

For the excess use the interval calculation of the inverse density
note with $r=c\sqrt t$. Its local mass is at most the total mass
$$
 \int W_1 1_{U>N}dx\le t^{-1/2}
 \frac{2 K^{1/\gamma}}{1-\gamma} N^{-(1-\gamma)/\gamma}.
$$
The interval calculation before replacing $b$ by relative entropy
bounds the excess cost by
$C_K N^{-(1-\gamma)/\gamma}(b/t+D)$, hence by an arbitrarily small
multiple of $D$. Choose $N$ first, then apply the bounded-part
argument. Since $qd^2\le2\int fdy$, this absorbs the entire $W_1$
cost near zero. The original entrance proof now applies with $W_0$.
On compact strips away from zero the same power bound satisfies
the earlier interval test by taking a sufficiently small fixed radius,
so the conclusion covers the stated interval.

## 2. A sufficient test for vanishing in probability

For the actual $W=b_V^2 M+J^2$ write here
$b_V^2=\Sigma((w-1)^2)$, $\Sigma=\pi_1+\pi_2$, $w=V/n_2$.
Assume $V$ is uniformly Lipschitz in the factor, bounded above and
away from zero, and $V_x$ bounded. Assume as $t\downarrow0$ that
$tM$ and
$\Sigma(|\sqrt t\,\partial_x\log\pi_2|^{2+\eta})$
are tight under $q_t$ for some $\eta>0$.
These are boundedness-in-probability tests, not exponential moments.

The common deterministic factor start and bounded SDE coefficients
give $\int q b_V^2=O(t)$ by comparing with $V(t,x,y_0)$ and Jensen.
Thus $b_V^2 tM\to0$ in probability. For $S=\partial_x\log\pi_2$,
$$
 |(n_2)_x|\le \|V_x\|_\infty+
 n_2 b_V\sqrt{\pi_2(S^2)} .
$$
Consequently $t\Sigma(|w_x|^2)\to0$ in probability. By Hölder,
$$
 t\Sigma((w-1)^2 S^2)
 \le \Sigma(|w-1|^{2(2+\eta)/\eta})^{\eta/(2+\eta)}
 \Sigma(|\sqrt t S|^{2+\eta})^{2/(2+\eta)}.
$$
The first factor tends to zero in probability by bounded contrast
and the second is tight. This proves $tJ^2\to0$ in probability.
One may always take $W_1\le W$ by truncating a proposed decomposition.

## 3. Scope

Already the logarithmic Sobolev assumption alone handles any bounded
$tW_1$ tending to zero in probability, without the interval assumption.
For the exact undamped power centered at the scalar diffusive scale,
vanishing in probability need not hold. A center escaping that scale
does give vanishing by tightness of the rescaled price. The result
does not derive the reference inequalities or the critical envelope
from (H), (L), (C), and has not been checked in Lean.
