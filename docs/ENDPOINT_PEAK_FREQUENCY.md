# A frequency test using only endpoint variance increments

Keep all background assumptions of [score peak frequency](SCORE_PEAK_FREQUENCY.md),
including the global exponential score input. The following change
removes the score from the **event being counted**. Use the same
slabs, radius range, active annulus and path cost. Round the cell
length $s/R_*$ down to the nearest power of two and use the dyadic
grid. For each cell meeting the annulus let $x_-,x_+$ be the
inward and outward endpoints of the concentric triple cell. Mark it if
$$
 v(t,x_+)-v(t,x_-)\ge \delta . \tag{1}
$$
Here $v$ is reference conditional variance. Only escaping annuli
are used, so the orientation is unambiguous at small times.

If a difference persists the frequency conclusion of the linked
note holds for some fixed $\delta>0$, with the same lower fraction
$(p_g-\beta)/(C_0-\beta)$ and the other parameters chosen there.
One can instead mark by the purely scalar condition
$$
 \log q(t,x_-)-\log q(t,x_+)\ge \delta' . \tag{2}
$$
In the production proof one can even require both (1) and (2).
The thresholds may depend on the desired frequency bound.

## 1. Flatness on the remaining high variance cells

Use the actual entropy radius and the good dates of
[weighted joint flatness](WEIGHTED_JOINT_FLATNESS.md), on a
slightly larger polynomial window. Call a cell relevant if it
meets the active annulus at some point of variance at least $d$.
For every $\eta>0$ one can choose positive thresholds in (1),(2)
so that on good dates every relevant cell failing either test has
$$
 \int_I\int |\nabla r(t,x,y)|/q(t,x)\,dy\,dx\le\eta \tag{3}
$$
for all sufficiently small slabs. As usual one may choose good
dates by diagonal extraction with a vanishing discarded fraction.

Indeed if this fails take violating sequences with both thresholds
tending to zero. The cell length divided by the local scale
$t/(1+|x-x_0|)$ stays between fixed positive constants by the
annulus bounds. Extract the locally uniform profiles of
[multiplier classification](MULTIPLIER_LAYER_CLASSIFICATION.md)
at the cell center, with endpoints converging in scaled coordinates.
The scalar profile $Q$ is positive nonincreasing in the outward
coordinate and $Qv_*=b$ is constant. Relevance implies $b>0$.
Failure of either test along a subsequence forces equality of
the limiting endpoint values of $Q$, hence constancy throughout
the triple cell.

The translation argument of section 1 of weighted joint flatness
now applies with weight one inside the triple cell: for two
positions there the two normalized masses and the midpoint mass
have the same limit. The Gaussian affinity lower bound followed
by increasing its fixed backward duration gives vanishing factor
$L^1$ distance of the unnormalized sections divided by the central
price density. Factor translations use the same Schur complement
estimate as there. This holds uniformly on the concentric double
cell by subsequence compactness. The difference quotient estimate
of section 2 there, with weight one, costs $C\lambda+o(1)$ for
a fixed scaled step $0<\lambda<1/2$. Its difference term tends
to zero by those translations. Sending $\lambda$ to zero and using
price comparability proves (3) by contradiction. No derivative
estimate on the variance enters.

## 2. Production on these cells

Use (1) of [path cost entropy](PATH_COST_ENTROPY.md), retaining
the sharper pre-discount cost $C H^2 W_{\rm disp}/t$ of dispersion
weighting on the relevant cells. Here $W_{\rm disp}$ is the
dispersion score quantity, distinct from the price weight $W$.
By bounded multiplier it is at most $C(1+(P+R)[S])$ with
$S=t|\nabla\log r|^2$. Keep the earlier discount on low variance
and the central and exterior estimates. Write $Z=\sqrt{Wq}H$.

Discard dates where the score logarithm bound $L(t)>Y$, of
vanishing fraction, using unrestricted production. On retained
dates truncate $S$ at $K_0Y$. The excess integrated against
$WqH^2(P+R)$ is bounded by $C E_W+O(e^{-2Y})$ for sufficiently
large fixed $K_0$. To see this use conditional entropy duality
for $(S-K_0Y)_+$ with parameter half the global exponent.
The conditional log moment is bounded by the conditional integral
of $e^{\eta_0 S}e^{-\eta_0 K_0Y/2}$ on the tail, where $\eta_0$
is the global exponent. Use $H^2\le2$, $W\le e^{Y/2}$ and
$L\le Y$ after integrating, and $H^2F\le2F$ for the entropy term.
The part below $\epsilon Y$ costs $2\epsilon Y E_W$.

For the middle part let $A=\{S>\epsilon Y\}$. By (3),
$\fint_I R[A]\,dx\le C\eta/\sqrt\epsilon$ since the cell length
is comparable to $\sqrt{t/Y}$. Outside a fraction at most
$C e^m\eta/\sqrt\epsilon$ of each such cell one has $R[A]\le e^{-m}$,
hence $H^2(P+R)[A]\le C F/m$ by conditional entropy duality.
On the exceptional fractions apply the interval supremum bound
to $Z$ exactly as in score peak frequency. After multiplication
by $K_0Y/t$ the contribution is at most
$$
 C K_0 e^m\eta/\sqrt\epsilon
 \left[(Y+L+1)E_W/s+\int WqD^2+\int WqF|\phi_x|^2
 +O(e^{-2Y}/s)\right].
$$
The last two integrals are absorbed by the dissipation and the
value-function gradient coefficient. Choose $\epsilon$ small,
$m$ large and then $\eta$ small. Thus unmarked relevant cells
have arbitrarily small normalized production cost.

On marked cells use the original crude truncation bound and the
price value function. On discarded dates include a spatially
constant potential $C(Y+L)/s$ from unrestricted truncation.
Its integrated cost is $o(Y)$ by the vanishing fraction and
bounded slab averages. Sections 2–3 of score peak frequency now
apply unchanged. Marking by either condition alone enlarges
the marked set, so the same necessary frequency holds separately.

This reduction does not show the required frequency is impossible.
In particular the global score bound remains a proof input even
for the scalar version. The proof has not been checked in Lean.
