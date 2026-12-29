# A necessary split in scalar bridges at the same endpoint

Use [scalar shoulder frequency](SCALAR_SHOULDER_FREQUENCY.md)
and its hypotheses. The bridges below refer solely to the scalar
Markov diffusion realizing the prescribed price marginals. No
Markov property is imposed on the price projection of the joint law.

Use outward coordinates, the slab scale $H=s/L$, and endpoint $l=l_+$
of the triple cell. For fixed $K>0$ put
$$
 A_K=H^{-2}\int_{t-KH^2}^t a(r,x_l)\,dr,\qquad
 P_K=\frac{l-X^{\rm out}_{t-KH^2}}{H A_K}.
$$
Take its scalar bridge law conditional on $X^{\rm out}_t=l$,
defined by transition densities. Under the hypotheses of the
frequency theorem, if a difference persists there are constants
$c,p_0>0$ such that for **each fixed sufficiently large** $K$
one may additionally require at the marked cells
$$
 \Pr(|P_K|<p_0/4\mid l)\ge c,\qquad
 \Pr(P_K>p_0\mid l)\ge c. \tag{1}
$$
The constants are independent of $K$. In particular the conditional
variance of the earlier scalar displacement is at least
$c^2(3p_0/4)^2 H^2 A_K^2$. This grows quadratically in $K$ in
scaled coordinates. The small-slab cutoff may depend on $K$.

## 1. A representation from the last Gaussian kernel

Consider an arbitrary sequence of good marked cells escaping as
in the linked note. The starting density ratios
$Q_j(w)=q_t(l+Hw)/q_t(l)$ converge along a subsequence locally
uniformly to a positive nonincreasing $Q$ with $Q(0)=1$.
Here and below a coordinate change of orientation is implicit.
By the drop and the shoulder, with constants independent of the
sequence,
$$
 Q(-b)\ge e^\delta,\quad 0<b\le3,\qquad Q(w)\ge c_*>0
 \quad(w\ge0).
$$
Indeed extract the triple width divided by $H$ in $[3/2,3]$,
and use the scalar ordered transition ratio up to the distant
shoulder endpoint, whose scaled distance diverges. The good-date
log ratio gives $Q(w)\le C\exp(C|w|)$ on the whole real line with
uniform constants, by taking the limit at each fixed $w$.

For fixed $K$ extract $A_K\to A\in[a_-K,a_+K]$. In the bridge
density replace the scalar transition by the Gaussian with variance
$H^2 A_K$ frozen at the terminal spatial position $l$.
The resulting measure on $P_K$ has total variation error $o(1)$.
Indeed the spatial freezing bound of
[conditional translations](CONDITIONAL_TRANSLATIONS.md) costs
$O_K(H)$ times a wider Gaussian. Its integral against the earlier
scalar law divided by $q_t(l)$ is bounded before the $O_K(H)$
factor by the future-time convolution estimate there. This works
for any fixed Gaussian widening since $H$ is comparable to the
local terminal scale on the active annulus. For a terminal shift
$Hw$, freezing at the original $l$ instead of the shifted endpoint
costs an additional $O_{K,w}(H)$ times a wider Gaussian, by (H).
The ratio of the two frozen kernels at the same earlier price is
$\exp(-wP_K-w^2/(2A_K))$. Hence the frozen measures have bounded
exponential moments of each fixed order by evaluating both shifts.
They are tight and Laplace transforms pass to limits by using
twice the order. Any limiting bridge law $\nu_A$ therefore satisfies
$$
 \int e^{-wp}\,d\nu_A(p)=e^{w^2/(2A)}Q(w). \tag{2}
$$
The exponential moment argument is for the frozen measures.
Total variation suffices for weak convergence of the actual bridges.

## 2. Removing the Gaussian noise

Keep the same limiting $Q$ and repeat for each positive integer
duration, taking a diagonal subsequence. As the integer tends to
infinity, $A$ tends to infinity. Formula (2) gives tightness and
uniform exponential moments at every fixed order for this family.
A subsequential limit $\nu$ has bilateral Laplace transform $Q$.
Since $Q(w)\le1$ for $w\ge0$, $\nu$ has no negative mass.
The exponential growth bound at negative arguments implies support
in $[0,C]$ for a uniform finite $C$ (increase $C$ if necessary).
Dominated convergence as $w\to+\infty$ gives
$\nu(\{0\})\ge c_*$. Choose $p_0>0$ with $6p_0<\delta/2$.
Then
$$
 \nu((2p_0,\infty))\ge
 (e^\delta-e^{6p_0})e^{-3C}>0
$$
by the drop at $-b$. Uniqueness of the bilateral Laplace transform
in (2) yields for the original fixed duration
$$
 \nu_A=\nu * \mathcal N(0,1/A).
$$
The common extraction can include any one prescribed real $K$.
Thus (1) follows in every limiting law with uniform slack for
$K$ sufficiently large, by the two mass bounds and $A\ge a_-K$.
The open-set lower bound for weak convergence and subsequence
contradiction give (1) on all sufficiently small good marked cells
for this $K$. The variance estimate follows by two independent
draws. The same discarded dates and path occupation count apply.

## 3. A sufficient scalar alternative

For example, a bound
$\operatorname{Var}(X^{\rm out}_{t-KH^2}\mid X^{\rm out}_t=l)
\le C_0 K H^2$ on the active windows, uniform in each large fixed
$K$ with the same $C_0$, would contradict (1) by first choosing
$K$ large, then taking small slabs. The same would hold for any
uniform $o(K^2)H^2$ bound. No such bridge estimate is derived
here from (H). This is a restriction on possible obstructions,
not a counterexample or a proof of general uniqueness. No Lean
verification is claimed.
