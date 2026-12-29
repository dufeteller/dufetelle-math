# A monotone graph in place of common normalized second moments

Use the calibrated product identities of
[unbounded scale recovery](UNBOUNDED_SCALE_RECOVERY.md).
For each candidate put $n_i=E_i[U\mid X]$ and
$F_i=E_i[U^2\mid X]/n_i$. They need not have the same normalized
second moment. Write $w=q(n_1-n_2)$ and $Z=aq(F_1-F_2)$.
The only order condition on the diffusion flux is
$$
 (n_1-n_2)(F_1-F_2)\ge0 \quad dt\,q_t(dx)\text{-a.e.} \tag{1}
$$
In particular the fluxes need not agree on the set of equal means.
There is no positive lower or finite upper bound on the secant slope.

## 1. A scalar contraction including vertical parts of the graph

Suppose distributionally on positive strips
$$
 w_t=\tfrac12(\partial_{xx}+\partial_x) Z-\partial_x C+G,
 \qquad wZ\ge0.
$$
Assume $w,Z\in L^1\cap L^2$, $C,G\in L^1$, weak traces at
Lebesgue dates, $G=0$ on $\{w=0\}$, and
$$
 \inf_{b\in C_c^\infty}\int_s^t\|C-bw\|_{L^\infty_x}\,du=0. \tag{2}
$$
For $w=C=0$ on a set no drift ratio there is necessary.
Then for almost all strip endpoints
$$
 \|w(t)\|_1\le\|w(s)\|_1+\iint(\operatorname{sgn}(w)G)_+. \tag{3}
$$

Fix a smooth compact terminal test bounded by one, a smooth compact
nonnegative potential $V$, and a smooth compact drift $b$ as in (2).
Use the backward tests of [rough scale duality](ROUGH_SCALE_DUALITY.md)
with diffusion $a_*$ between $\eta$ and $N$, $0<\eta<1<N$,
and let $h=\phi_x$, $D\phi=\phi_{xx}-\phi_x$.
The maximum principle, the total variation estimate and resolvent
argument there give
$$
 |\phi|\le1,\quad\sup_u\|h\|_1\le M,\quad
 \iint a_* h^2\le C_b(1+N).
$$
Here $M$ depends on the terminal test and $V$, not $b$.
Crucially the gradient energy estimate also gives
$$
 \sup_u\int h^2+\iint a_*|D\phi|^2\le C_b'(1+N) \tag{4}
$$
independently of $\eta$. In reverse time test by $-\phi_{xx}$.
The diffusion cross term costs a small fraction of
$\int a_*\phi_{xx}^2$ plus a constant times $\int a_*h^2$.
Integrate $-bh h_x$ by parts to get $\int b_x h^2/2$.
The potential term $\int V\phi h_x$ gives
$-\int V h^2-\int V_x\phi h$. Use the variation estimate and
Grönwall. The periodic approximation of the linked proof applies
with $b,V$ fixed. No derivative of $a_*$ occurs.

## 2. The set where the two means agree

Take $\eta=N^{-3}$. Define $a_N$ by clipping $Z/w$ to $[\eta,N]$
on $\{w\ne0\}$, and put $a_N=N$ on $S=\{w=0\}$. For each $N$
smooth this measurable coefficient inside the same bounds so that
$$
 \|(a_*-a_N)w\|_2+\|(1-a_*/N)Z1_S\|_2\le N^{-5}.
$$
This is possible by dominated convergence. In the pairing of
$(Z-a_*w)D\phi$ on $S^c$ one may arrange as well
$$
 \int_{S^c}|Z-a_*w|^2/a_*
 \le N^{-1}\int_{\{w\ne0,\ Z/w>N\}} Z^2+\eta\int w^2+N^{-5}.
$$
Indeed this bound without the last error holds before smoothing,
and the integral converges at each fixed $N$. By (4) the pairing
on $S^c$ tends to zero as $N\to\infty$.

On $S$, the coefficient clipping alone would leave the entire
flux. Instead $T_N=(a_*/N)D\phi$ is bounded in space-time $L^2$
by (4) and $a_*\le N$. The backward equation gives
$$
 T_N=2(-\phi_t-b\phi_x+V\phi)/N .
$$
This tends to zero in distributions by boundedness of $\phi$
and smoothness of the fixed $b,V$. Hence $T_N$ tends weakly to
zero in $L^2$. Pair with the fixed $Z1_S$. The difference from
pairing $D\phi$ with $Z1_S$ costs at most
$N^{-5}\|D\phi\|_2=O_b(N^{-3})$ by (4). This proves the requisite
cancellation even if the flux is nonzero on the tie set.

Test the weak equation as in rough scale duality. After taking
$N\to\infty$ the remaining drift error is at most
$M\int_s^t\|C-bw\|_\infty$. Send this to zero by (2) with the
potential fixed. Finally approximate the truncated negative part
of $G/w$ by nonnegative smooth potentials as in the linked proof.
The resulting source norm tends to $\iint(\operatorname{sgn}(w)G)_+$,
which proves (3).

## 3. Consequences for positive multipliers

The product identities give precisely this equation with the
mixed flux and source of unbounded scale recovery. Under its
Osgood and initial trace bounds, (3) gives equality of the means.
The retained fixed-mean uniqueness theorem then identifies
trajectory laws separately. The flux moment test of rough scale
duality applies to each $qF_i$ individually.

For affine $g=\gamma_0+\gamma_1 U$ and
$c=\gamma_2\sqrt U$ with bounded coefficients,
$G=\gamma_1 w$ and
$C=q\sqrt a\,\gamma_2(\sqrt{n_1}-\sqrt{n_2})$.
For example (2) holds if $w,C$ are continuous in price almost
everywhere in time, vanish at infinity and their sup norms are
time integrable on the strip. Indeed $C=0$ on $w=0$, so
$b_\epsilon=Cw/(w^2+\epsilon)$ has residual tending uniformly
to zero at each such date by compactness and decay. Use dominated
convergence in time. To approximate $b_\epsilon$ truncate its
values first, which preserves the residual bound by $|C|$,
then approximate the bounded truncation in the spatial supremum
norm integrated against $\|w\|_\infty dt$ by smooth compact
functions using separability of $C_0(\mathbb R)$ and time
approximation. For zero mixed flux no such condition is required.

Common normalized second moments imply (1) by $F_i=n_i r_2$.
The converse fails even sectionwise: a constant multiplier one
and a variable taking values one and three equally have ordered
means and ordered $F_i$ but distinct normalized second moments.
Also (1) is not automatic: a variable taking $1/2$ and $9/2$
with probabilities $7/8$ and $1/8$ has mean one and $F=11/4$,
whereas a constant two has mean two and $F=2$. These are tests
of the algebraic implication only, not calibrated counterexamples.

This result trades the second moment identity for an order
condition and a drift approximation input. It has not been shown
that all candidate laws satisfy them under (H), (L), (C).
No Lean verification is claimed.
