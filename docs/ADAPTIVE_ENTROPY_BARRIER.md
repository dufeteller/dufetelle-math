# An adaptive entropy barrier from two scalar tail lengths

Use the autonomous joint assumptions and strip inputs of
[half-power persistence](HALF_POWER_PERSISTENCE.md), dropping its
scalar half-power condition. Write $E$ for relative entropy and
$y=1+\log(1/E)$ in the nonzero case. Suppose the signed primitive
of [one-sided conditioning](ONE_SIDED_CLOCK_BARRIER.md) is
$O(t^{1+p})$ for some $p>0$. Let $\alpha>0$ be a global scalar
tail exponent as in [endpoint power](SCALAR_ENDPOINT_POWER.md).
For $\alpha\ge1/2$ the earlier result already applies. For
$0<\alpha<1/2$ put
$$
 M_g=\frac{1-\kappa}{1-2\alpha},\qquad
 M_p=1-\kappa+2p,\qquad J(t)=1+\log(1/t).
$$
Then any nonzero difference must satisfy for every sufficiently
small $t$
$$
 y(t)\ge c\max\left\{t^{-1-2M_g},
                   t^{-1-2M_p}J(t)^{-16}\right\}. \tag{1}
$$
In particular an upper growth bound $y(t)=O(t^{-P_0})$ with
$P_0<\max(1+2M_g,3-2\kappa+4p)$ gives equality of the one-time
laws, followed by the retained strip argument for trajectory laws.
The global term alone does not require any signed primitive input.

## 1. Keep the actual tail length

In a nonzero case take $Y=y(2s)$, $L=\sqrt{sY}$. The unrestricted
growth estimates give $L$ bounded below and at most polynomial in
$1/s$. Along any sequence with $L\to\infty$ use on all comparable
shells and the enlarged slab the common length
$$
 D=s\min\{L^{-\alpha},L^{-1}+s^p(1+\log L)^4\},\qquad H=s/L .
$$
Indeed the global bound and the one-sided barrier separately give
$Q/q\le C D$ when combined by taking the smaller bound. The constants
are uniform for fixed multiples of the shell. Also $C_{\rm ex}/Q$
and $U=J_{\rm ex}/C_{\rm ex}$ are $O(D)$: integrate to a sufficiently
large fixed multiple using the tail hazard, twice with nested
multiples, as in [slab averaging](SLAB_AVERAGED_PRICE_CLOCK.md).
Beyond these multiples the scalar Gaussian upper bounds dominate
the required remainders by comparison with the inner Gaussian
lower bounds. Here $D\ge H$ is at worst polynomially small.

For the entropy smoothing step enlarge $D$ if necessary to
$\widehat D=\max(D,H\log(2+L))$. This ensures
$\widehat D/H\to\infty$ and costs only
$O(s^{1-\kappa}\log^2(2+L)/L)$ in the ratio below.
With $\xi=s^{-\kappa}\widehat D^2/H$ one obtains
$$
 \xi\le C s^{1-\kappa}\left(
 \frac{\log^2(2+L)}{L}+
 \min\{L^{1-2\alpha},s^{2p}L(1+\log L)^8\}\right).
$$
This bound concerns entropy localization. It does not assert a
pointwise half-power scalar estimate on the larger window.

## 2. A sequential slab implication

Whenever $\xi\to0$ along such a sequence the proof of half-power
persistence gives $y(s)\le(3/2)y(2s)$ eventually along it.
For clarity, take $e=s^{-\kappa}\widehat D$ and
$W=c_d\min(\widehat D,H/\sqrt e)$. Then $e\to0$,
$W/H\to\infty$ and $e\widehat D^2/W^2\le C_d(e+\xi^2)$.
The clock integration on windows of length $O(W^2)$ has error
$O(s^{-\kappa}(\widehat D+W^2/H))=o(W^2/\widehat D^2)$.
Thus the short and backward packing classes each cost $O(\xi)$
in time fraction. Only finitely many comparable shells are active,
and the translated scalar good-date estimates are uniform for
these deterministic lengths. The smoothing cost divided by $Y$
is $O(H^2/\widehat D^2)$ by the squared-kernel argument.
The [path cost comparison](PATH_COST_ENTROPY.md) yields the stated
slab implication. Bounded $L$ uses its compact case directly.

## 3. A single sequence of small ratios would suffice

Define, for $t$ small,
$$
 B(t)=\max\{t^{-1-2M_g},t^{-1-2M_p}J(t)^{-16}\}.
$$
If $y(2s)/B(2s)\to0$, the preceding slab implication holds.
Indeed on indices where the first term realizes the maximum,
$L=o(s^{-M_g})$. On the other indices,
$L=o(s^{-M_p}J(s)^{-8})$, and $\log(2+L)=O(J(s))$.
In the two cases respectively the first or second entry of the
minimum in the estimate of $\xi$ tends to zero after multiplication
by $s^{1-\kappa}$. Split off bounded subsequences of $L$ as needed.

By sequential contradiction there exist $\delta,t_0>0$ such that
$y(t)\le\delta B(t)$ at any $t<t_0$ implies
$y(t/2)\le(3/2)y(t)$. Both powers defining $B$ exceed one, so
$B(t/2)\ge2B(t)$ after decreasing $t_0$. Consequently the same
hypothesis holds at $t/2$ and all later halvings. Iteration violates
the lower bound $y(u)\ge c/u$. This proves (1) and the claimed
conditional uniqueness implication. In particular the primitive
term improves the previous sufficient exponent $1+4p$ by allowing
every exponent strictly below $3-2\kappa+4p$.

The necessary lower bound (1) by itself is compatible with nonzero
entropy. The proof does not bound the unrestricted growth exponent
by the required threshold under (H), (L), (C). No Lean verification
is claimed.
