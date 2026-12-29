# One integrated reference score for both entrance and comparison

Use [multiplier concentration](MULTIPLIER_SQUARE_DINI.md) with bounded
$\ell$ (one can cap it at a fixed constant by bounded contrast).
Replace the pointwise score bound throughout by
$$
 \sup_{0<t\le T}\iint p_2\exp(\eta t|\nabla\log p_2|^2)<\infty
 \tag{1}
$$
for some $\eta>0$. Retain the smooth positive strip assumptions.
In the reference concentration hypothesis one may enlarge $L_2$ to
$$
 L_2=1+X^2+\log\pi_2\exp(\eta[Y^2+t|\nabla\log p_2|^2]),
 \qquad L=L_2+\pi_1(Y^2).
$$
Decrease $\eta$ first for the joint moment by Cauchy–Schwarz.
As before $\int q e^{cL}\le C$ uniformly. We prove the same path
uniqueness conclusion without assuming a score moment under law one.

## 1. A density lower estimate from a weighted derivative

At fixed price let $f_i$ be the conditional densities in the rescaled
factor $Y$. Put $g=-\log f_2$. Then
$\int e^{\eta |g'|^2} f_2\le e^{L_2}$.
Since $\pi_2(Y^2)\le C L_2$, there exists $y_*$ with
$|y_*|\le C\sqrt{L_2}$ and $f_2(y_*)\ge c/\sqrt{L_2}$ by averaging.
On the segment from $y_*$ to $y$ of length $d>0$, let $M$ be the
maximum of $g$. Jensen with normalized Lebesgue measure gives
$$
 \eta\left(\frac1d\int |g'|\right)^2
 \le L_2+M-\log d,
$$
where the integral is on the segment. Thus
$M\le g(y_*)+d\sqrt{(L_2+M-\log d)/\eta}$.
Young and boundedness of $d^2\log^+(1/d)$ yield
$$
 -\log f_2(y)\le C(L_2+y^2).
$$
Also $\sup f_2\le\int |f_2'|\le C\sqrt{L_2}$ by Jensen.
These estimates are conditional, with a random cost in price.

## 2. Pay for large conditional entropy by factor dissipation

Let $H=\mathrm{KL}(\pi_1\mid\pi_2)$,
$I_X=\pi_1(|\partial_Y\log(f_1/f_2)|^2)$.
Entropy duality gives
$t\pi_1(|\nabla\log p_2|^2)\le C(L+H)$.
Consequently the Fisher information of $f_1$ is at most
$C(I_X+L+H)$, and the squared supremum of $f_1$ obeys that bound.
The preceding lower estimate gives
$$
 H\le CL+\tfrac12\log(1+C(I_X+L+H))
 \le C' L+C'\log(1+I_X).
$$
The second step absorbs a logarithm of $1+H$.
All these tests apply at regular prices with finite conditional
entropy and dissipation, as in the strip hypotheses.

The reference score $S=\partial_x\log\pi_2$ is obtained by centering
the joint price score. Jensen and (1) in conditional form give
$\pi_2\exp(c t S^2/L)\le C$. Thus all reference-only bounds of
the multiplier proof remain valid, including the bound on $w_x$.
Only the two-law potential changes to $M_{\rm flux}\le C(L+H)/t$.

Fix a large $K$. Where $H\le KL$, the multiplier proof applies
unchanged with constants depending on $K$, giving error at most
$C_K j L\log(e+L)\min(H,L)$.
Where $H>KL$, use the same centered and uncentered split but
only the crude estimates
$$
 b^2\le C\ell^2 L,\qquad
 |(\pi_1-\pi_2)((w-1)S)|^2\le C b^2(L+H)/t .
$$
Together with $|w_x|^2\le CjL\log(e+L)$ the error on this set
is at most $Cj H^2$ with constant independent of $K\ge2$.
Yet for $K$ sufficiently large the entropy bound above gives
$I_X\ge \exp(H/(2C'))-1$ there. Since $tj=\ell^2$ is bounded
and the conditional factor dissipation dominates $c I_X/t$,
enlarging $K$ absorbs this entire error. Therefore the parent
double-logarithmic differential estimate holds with a positive
fraction of dissipation left.

## 3. Trace without a pointwise score

The resulting cost is bounded by $Cj$ before closure.
Writing $I=\int q I_X$, integration of the conditional entropy bound
and Jensen yield $E\le C+C\log(1+I)$. As in
[one-score entrance](ONE_SCORE_ENTROPY_TRACE.md), subtract a primitive
of $Cj$ from $E$. Above a sufficiently large threshold the resulting
nonincreasing function $U$ satisfies $U'\le-c e^{U/C}/t$.
Integrating the derivative of $e^{-U/C}$ backwards excludes this.
Thus $E$ is bounded and there are dates with $I\to0$.

On prices with $L\le R$ both conditional second moments are bounded
and the first section gives uniform upper and positive lower bounds
for $f_2$ on each fixed factor interval. The interval Poincaré
argument of the linked trace proof yields averaged Hellinger
convergence, since $q(L>R)\le Ce^{-cR}$. For uniform integrability
of the positive log ratio use
$$
 \log^+(f_1/f_2)\le \log^+\sup f_1+C(L_2+Y^2).
$$
The squared supremum estimate has bounded price integral along
the sequence, and the polynomial terms have bounded second moments.
Hence $E\to0$ along the sequence. The same double-log Osgood and
linear restart arguments finish the proof.

The integrated score condition is still a substantive additional
hypothesis. Ordinary Fisher dissipation alone does not imply (1).
The result retains bounded contrast and ellipticity and has not been
verified in Lean.
