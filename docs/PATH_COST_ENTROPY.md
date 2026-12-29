# A path cost for entropy production in the wings

## Conditional result

Use the autonomous hypotheses of [peak occupation](PEAK_OCCUPATION.md)
and the entropy, score, density, trace, signed integrations and
positive-strip comparison inputs of [averaged variance](AVERAGED_VARIANCE.md).
In particular assume a joint point start, bounded elliptic coefficients,
strict correlation gap, bounded drift, smooth autonomous bounded positive
multiplier separated from zero, and $\operatorname{Lip}_x n\le Ct^{-\kappa}$
with $\kappa<1/2$. Retain the global exponential joint reference score
input with dyadic bounds. Suppose the scalar tail admits an exponent
$\alpha\ge2/3$ in the power estimate of [suffix control](SCALAR_SUFFIX_CONTROL.md).
Then the joint laws agree at each date and subsequently on path space.
There is no peak selection hypothesis and no upper threshold on the
entropy growth exponent. The available power estimate does not supply
this exponent for arbitrary target contrast.

The key point is to localize the entropy by a price weight constructed
from a deterministic optimal control problem. The price of travel is
quadratic and bounds the total variation of relevant paths.

## 1. Local production

Use $P=p/q,R=r/q,F=\mathrm{KL}(P\Vert R)$, $H$ the Hellinger distance,
$G=\nabla\log r$, $v=R[(V-n)^2]$, $D^2=P[|\nabla\log(p/r)|^2]$.
Let $J=1+\eta^{-1}\log R[\exp(\eta t|G|^2)]$ and choose
$L(t)\ge1$ with bounded dyadic averages so $\int q e^{\eta J}\le e^L$.
Write $W=e^\phi$ for a price weight with bounded derivatives on each
fixed slab, absolutely continuous in time. Set $E_W=\int WqF$.
For fixed $d>0$ small let $m_d=1+\log(D_0^2/d)$, $D_0$ a positive
oscillation upper bound. Then
$$
 E_W'+c\int WqD^2\le
 \int WqF[\phi_t+C(1/t+|\phi_x|^2+|\phi_{xx}|)]
 +\frac Ct\int Wq\min(H^2J,FJ/m(v)), \tag{1}
$$
where $m(v)=1+\log(D_0^2/v)$ with the infinite convention at zero.

Here are details concerning the nonconstant weight. In twice the
entropy derivative the mismatch is
$2\iint r(\mathcal L_1-\mathcal L_2)[W(p/r-1)]$ in addition to
the ordinary dissipation and the generator on the weight. Use the
signed mixed integrations of [dispersion weighting](DISPERSION_WEIGHTED_TAIL.md)
on this whole product. With $f=p/r$, $A,c_1$ the first price and mixed
covariances and $\Delta A,\Delta c$ their differences, the mismatch is
$$
 \iint[-r\Delta A-\partial_x(r\Delta A)+2\partial_y(r\Delta c)]
 [W f_x+W_x(f-1)]-4\iint\partial_x(r\Delta c)W f_y .
$$
Thus the unit weight section estimate is multiplied by $W$ and
there is one extra term. With $B=\partial_x\log(m/n)$ for the
two conditional means, the first bracket divided by $r$ is bounded
by $C(|B|+|m-n|(1+|G|+|n_x|))$. As in dispersion weighting,
$|B|\le C(D+KH)$ where
$tK^2=t+(P+R)[(V-n)^2 t|G|^2]+(P+R)[(V-n)^2](P+R)[t|G|^2]$.
Hellinger Cauchy-Schwarz and $|m-n|\le C H\sqrt{(P+R)[(V-n)^2]}$
bound the extra term by $C W|\phi_x|H(D+KH)$ per unit price mass.
Use Young and [variance discount](REFERENCE_VARIANCE_DISCOUNT.md),
equation (2), to get (1). The generator on the weight uses only
bounded coefficients. These computations use the retained strip
cutoffs, or bounded smooth weights followed by time approximation.

## 2. Reducing the price potential to a moving set

Suppose the entropy is nonzero. On $[s,2s]$ put
$Y=1+\log(1/E(2s))$, $R_*=\sqrt{sY}$. The two growth bounds give
$Y\ge c/s$ and $Y\le C s^{-P_0}$ for some finite $P_0$.
Throughout the proof take $0\le\phi\le Y/2$, with spatial derivatives
bounded by fixed powers of $1/s$. Put $l=|x-x_0|$.

For any small fixed $\epsilon>0$ the last integral in (1) can be
bounded by
$$
 C(\epsilon Y+L+1+Y/m_d)E_W+
 C K_0 Y\int_{\mathcal A_t}WqF
 +o(s^N)\,s\int WqD^2+O(e^{-2Y}), \tag{2}
$$
for any fixed $N$, with
$\mathcal A_t=\{a R_*\le l\le B_*R_*,\ v(t,x)\ge d\}$.
Here $K_0,B_*$ are sufficiently large fixed constants and $a>0$
sufficiently small depending on $\epsilon$.

Indeed truncate $J$ at $K_0(Y+L)$ using $H^2\le2$ and its exponential
moment. The discarded weighted cost is $O(e^{-2Y})$ for large $K_0$.
Beyond $B_*R_*$ use Cauchy-Schwarz, the Gaussian tail and
$\int qJ^2\le C(1+L)^2$. To avoid an unbounded factor $L$ there,
first split at $J=K_0 L$ and charge the lower part to $C L E_W$,
using $\int_{J>K_0 L}qJ^2\le C$ for the rest.
On low variance use $m(v)\ge m_d$. It remains to justify a lower
truncation level on $l<aR_*$.

Put $Z=\sqrt{Wq}H$, $I=\int WqD^2$, $M=\int Z^2 J$.
Differentiating the norm of $\sqrt p-\sqrt r$ in the factor space
gives
$$
 \int |Z'|^2\le C I+C\|\phi_x\|_\infty^2 E_W+C(M+E_W)/s .
$$
Indeed the price derivative of the difference has terms
$\sqrt p\,\partial_x\log(p/r)/2$ and
$(\sqrt p-\sqrt r)G_x/2$. For the second, split $t|G|^2$ at $J$,
then use the entropy bound on the excess under $P+R$ from variance
discount, retaining the Hellinger factor from differentiating the
norm. More explicitly the score part of the **norm derivative**
is at most $C\sqrt q H\sqrt{(P+R)[|G|^2]}$ by Cauchy-Schwarz.
Use $H^2(1+F)\le3F$. Global truncation as above gives
$M\le C(Y+L)E_W+O(e^{-2Y})$.

The scalar Gaussian lower bound on $l<aR_*$ gives
$\int_{l<aR_*,\,J>\epsilon Y+K_0 L} J\,dx\le C e^{-c_\epsilon Y-L}$
for small $a$, by exponential truncation. Multiply by
$\|Z\|_\infty^2\le C(\|Z\|_2^2+\|Z'\|_2^2)$.
The exponential absorbs all polynomial factors and $L$, proving
(2). All derivative estimates can first be applied on compact
intervals and exhausted using the finite strip integrals.

## 3. The value function

Choose $\delta=c_d s^\kappa$ small enough for the motion estimate
in peak occupation at height $d/2$ on both rays. Let $A(t,x)$ be
a spatial Lipschitz majorant of $1_{\mathcal A_t}$ in $[0,1]$
equal to one within distance $\delta/16$ of the set and zero
outside distance $\delta/4$, of Lipschitz constant $C/\delta$.
Use zero for an empty set. Measurability follows from strip
continuity and compact price windows. If the inner radius is
small, reduce $c_d$ so the enlarged set stays above $aR_*/2$,
using $R_*\ge c'>0$. For constants $K,C_1$ larger than the
potential and gradient coefficients in (1)–(2), define
$$
 u(t,x)=\sup_{\gamma(t)=x}
 \int_t^{2s}\left[K(Y/s)A(r,\gamma(r))
             -|\dot\gamma(r)|^2/(4C_1)\right]dr
$$
over absolutely continuous paths. The constant path gives a
nonnegative value. Paths with nonnegative payoff have variation
at most $2\sqrt{C_1K}R_*$ by Cauchy-Schwarz.

Uniformly in these paths the fraction of slab time in the support
of $A$ tends to zero. Indeed on good dates there choose an actual
peak within $\delta/3$ of the path whenever $A>0$. On any shell
the truncated variation at resolution $\delta$ of those choices
is at most the path variation, by the triangle inequality on every
partition. The shell radii are comparable to $R_*$ up to constants
depending on $a,B_*$, with only a bounded number of shells, using
a fixed compact piece when necessary. Apply the motion version of
[peak occupation](PEAK_OCCUPATION.md), whose proof uses sampled
positions on arbitrary subsets of dates. The resulting fraction is
$O_{a,B_*,d,K,C_1}(s^{1-\kappa})$ plus the common discarded fraction,
since $\alpha\ge2/3$. One can use the measurable dates where
$A(r,\gamma(r))>0$ directly as the packing set. The window is
polynomial by the upper bound on $Y$. Consequently
$0\le u\le o(Y)$ uniformly.

For clarity, translating paths gives $\operatorname{Lip}_x u\le
CKY/\delta$. Splitting paths at an intermediate time gives the
dynamic programming identity by concatenation. Waiting gives one
time inequality, and the other follows by bounding the change from
the intermediate displacement by the spatial Lipschitz constant
times its length minus its quadratic cost. Thus $u$ is Lipschitz
in time for fixed $s$. At differentiability points use each constant
rational velocity on a short initial interval then continue optimally.
Lebesgue differentiation in time for $A$ holds simultaneously at
all spatial points via a countable dense set and the spatial Lipschitz
bound. Taking the supremum over velocities yields almost everywhere
$$
 u_t+C_1|u_x|^2+K(Y/s)A\le0 .
$$
Convolve in space with a smooth probability kernel supported within
$\delta/16$. Jensen gives the same inequality for $\phi$ with $A$
replaced by $1_{\mathcal A_t}$. We have $\phi(2s)=0$,
$0\le\phi\le o(Y)$ and $\|\phi_{xx}\|_\infty\le C K Y/\delta^2$.
In particular $s\|\phi_{xx}\|_\infty=o(Y)$ because $\kappa<1/2$.
These weights have all the bounds used in section 2.

## 4. Closing the comparison

Use (2) in (1), absorb the gradient cost and apply the value
inequality. The $L$ term integrates to $O(1)$ after division by
$s$. Grönwall on the slab gives
$$
 E(2s)\le\exp\{[C(\epsilon+1/m_d)+o(1)]Y\}
              (E(s)+C e^{-2Y}).
$$
Here the initial weight contributes only $e^{o(Y)}$.
The constant outside the small parameters is independent of $d$
and $\epsilon$. Choose them so the exponent coefficient is below
$1/4$ for all sufficiently small $s$. Since $E(2s)=e^{1-Y}$,
this gives $1+\log(1/E(s))\le(3/2)Y$ eventually.
Dyadic iteration contradicts the lower bound $c/s$.
Thus equality holds at every date and the retained separate strip
argument identifies trajectory laws.

This analytical argument is not Lean verified. In particular the
global score and first mean inputs, bounded ellipticity, autonomous
multiplier and scalar exponent restriction remain. It does not
establish uniqueness under (H), (L), (C) alone.
