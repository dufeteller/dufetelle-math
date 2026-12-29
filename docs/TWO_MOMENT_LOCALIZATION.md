# Two spatial moments suffice in place of conditional transport

## Conditional theorem

Use the joint point setting of [averaged gradients](AVERAGED_CONDITIONAL_GRADIENTS.md)
with **no** Wasserstein transport assumption. Keep the full target
(H), bounded elliptic joint setting, strict correlation gap, bounded
drift, Lipschitz spatial primitives, global exponential reference
joint score with the dyadic bounds, trace, density and strip inputs
of that comparison. Take a bounded uniformly positive multiplier
$V(x,y)$ independent of time, with no monotonicity. Assume for the
reference conditional density $R$ only the following spatial moment
condition in place of transport:
$$
 n=R[V],\quad n_2=R[V^2],\qquad
 \operatorname{Lip}_x n+\operatorname{Lip}_x n_2\le C t^{-\kappa},
 \qquad 0\le\kappa<1. \tag{1}
$$
Then the one-time joint laws agree and the trajectory laws agree.
The same proof allows time dependence if for each fixed $K$
the spatial supremum of $|V(s)-V(t)|$ tends uniformly to zero
for $t\le s\le t+Kt^2$. No time regularity of the target is used.
The moment condition is additional. In particular it holds for
a constant multiplier even in the [midpoint obstruction](SCALAR_MIDPOINT_OBSTRUCTION.md).

## 1. Scalar profiles at high variance

Put $v=n_2-n^2$, $h=t/(1+|x-x_0|)$ and use the good dates of
[conditional translations](CONDITIONAL_TRANSLATIONS.md), so the
scalar log density increment estimate there holds. For every
fixed $d,K>0$ we claim uniformly on $v(t,x)\ge d$,
$$
 \sup_{|z|\le Kh}
 |\log q(t,x+z)+\log q(t,x-z)-2\log q(t,x)|\to0 . \tag{2}
$$

Take any sequence of such dates and prices tending to time zero.
Use the rescaled price variable $w=(X-x)/h$, time $s=t+h^2 u$
and write $Q_u(w)=q(s,x+hw)/q(t,x)$, suppressing sequence indices.
At $u=0$ the two-sided log increment proof there gives on compact
sets an equicontinuous family in the limit. More explicitly the
increment over a scaled distance $r\le1$ in a fixed compact is at
most $C r+C(hr/\sqrt t)\sqrt{\log_+(C\sqrt t/(hr))}$, by segment
Jensen using the scalar lower bound and the good-date score bound.
Extract a positive continuous limit $Q$ with $Q(0)=1$. On
$0\le u\le1$ the $Q_u$ are bounded above and separated from zero
on each fixed compact by scalar Gaussian convolution and the
initial global ratio bound of conditional translations.

The limiting profile is monotone. If $x\ge x_0$, the ratio of
the original density to the transition density at the same date
started at $x$ at time zero is nonincreasing in terminal price by
the two-independent-path meeting argument of
[ordered transitions](PERIODIC_EXTERIOR_TARGET.md). The denominator
divided by its central value tends uniformly to one on each scaled
compact: the scalar kernel frozen at the starting point has
absolute error $O(\sqrt t)t^{-1/2}$ by the proof of (4) in
conditional translations, and $h/\sqrt t\to0$. Thus $Q$ is
nonincreasing. The opposite orientation gives nondecreasing $Q$,
after selecting a subsequence on one side.

We show $Q''$ is proportional to $Q$ in distributions. Extract
also limits $n_*,n_{2*}$ of the two moments at $(t,x)$.
For a smooth compact test $\phi$ let $M_\phi(u)=\int Q_u\phi$.
The scalar equation implies
$$
 M_\phi(u)-M_\phi(0)
 =\tfrac12\int_0^u a(t+h^2 j,x)M_{\phi''}(j)\,dj+O_\phi(hu).
$$
Hence $M_\phi(u)=M_\phi(0)+O_\phi(u)$, also for $\phi''$.
On a fixed scaled compact the two moments differ from their values
at the center at the same date by $O(h t^{-\kappa})=o(1)$.
Moreover for $i=1,2$ their central values at time $s$ differ from
their values at $t$ by $O(u)+o(1)$ uniformly on $[0,1]$.
To see this test the joint equation by $\phi(w)V(t,X,Y)^i$
with a fixed nonnegative nonzero $\phi$, mollifying the spatial
profile at scale $h$. Divide by $h q(t,x)$. The price second
derivative on $\phi$ gives a bounded term by local bounds for
$Q_u$. All terms with derivatives on the profile or first-order
terms cost $O(h)$ in scaled time since the first derivatives
are bounded and second derivatives are $O(1/h)$. Removing the
mollification and unfreezing the multiplier costs $o(1)$.
Divide by $M_\phi(u)$, bounded below. Factor cutoffs are justified
by bounded coefficients and moments on each fixed positive strip.

For an arbitrary test $\phi$, the same calculation with $i=1$
now gives, writing $n(u)=n(s,x)$ and
$A(u)=\int_0^u a(t+h^2 j,x)\,dj$,
$$
 n(u) M_\phi(u)-n(0)M_\phi(0)
 =\tfrac12 A(u)\frac{n_2(t,x)}{n(0)} M_{\phi''}(0)
    +O_\phi(u^2)+o(1).
$$
Subtract $n(u)$ times the scalar increment. The result is
$$
 [n(u)-n(0)] M_\phi(0)
 =\tfrac12 A(u)\frac{v(t,x)}{n(0)}M_{\phi''}(0)
    +O_\phi(u^2)+o(1).
$$
Eliminate the common left coefficient with a second test of
positive limiting mass. Divide by $A(u)\ge a_-u$ and use
$v(t,x)\ge d$. First pass along the sequence at fixed $u>0$,
then let $u\downarrow0$. This gives
$\int Q\phi''=\lambda\int Q\phi$ for all tests with a common
constant $\lambda$. A positive monotone solution on the whole
line is a single exponential or constant: negative $\lambda$
gives oscillation, zero gives an affine function, and positive
$\lambda$ permits only one of the two exponential directions.
This proves (2) by subsequence contradiction.

## 2. Averaged gradients only where needed

The [affinity proof](SCALAR_MIDPOINT_AFFINITY.md) applies on
$v\ge d$ using (2) at level $d/2$, because every price within
a fixed multiple of $h$ remains above $d/2$ by (1). Thus both
conditional translations vanish there. The kernel and gradient
estimates of that note require only (1) for the covariance.
Consequently (1) of averaged gradients holds on every admissible
cell meeting $v\ge d$, uniformly on good dates. The gradient
splitting and its polynomial union bound do not use transport.
Only the final difference quotient uses translations, on a fixed
enlargement where the same variance lower bound holds.

## 3. Splitting the production without differentiating time cutoffs

Use the notation of [conditional score comparison](CONDITIONAL_SCORE_IN_PROBABILITY.md).
If there is a difference, put $Y=1+\log(1/E)$ for the joint
relative entropy $E$. By [two growth estimates](TWO_GROWTH.md),
$c/t\le Y\le C t^{-P_0}$ near zero. Write $H$ for the conditional
Hellinger distance, $F$ for conditional relative entropy,
$P$ for the competitor section, $N=P+R$ and $S=t|\nabla\log R|^2$.
Use $L(t)\ge1$ with bounded dyadic first averages to dominate
the logarithms of the retained exponential moments of both joint
and conditional scaled scores under $qN$ as in the linked proof.

Take $\chi=\chi_0(v/d)$ with smooth $0\le\chi_0\le1$ zero up to
one and one from two onwards. Split the **already integrated**
signed entropy production integrand with $\chi^2$ and $1-\chi^2$,
after the integrations by parts giving the common centered identity
in [dispersion weighting](DISPERSION_WEIGHTED_TAIL.md).
No time-dependent localized entropy is differentiated.

On $1-\chi^2$ use the pointwise production estimate of dispersion
weighting and [reference variance discount](REFERENCE_VARIANCE_DISCOUNT.md).
Keep a fixed positive fraction of its dissipation by Young's
inequality. With $J$ the reference joint exponential score logarithm
there and $D_d=1+\log(D_0^2/(2d))$ for a fixed positive oscillation
upper bound $D_0$, the cost in $tE'$ is bounded by
$$
 CE+C\int q\min(FJ/D_d,H^2J)
 \le CE+C E(Y+L)/D_d .
$$
For the last inequality split at $J=K(Y+L)$ with fixed sufficiently
large $K$ and use the exponential moment above the split.

On $\chi^2$ use [marginal cancellation](PRICE_SCORE_CANCEL.md)
and [the full scalar form](FULL_TARGET_FORM.md). Use the scalar
form with $f=\chi\sqrt{\Phi(m/n)}$, where $m=P[V]$ and
$\Phi(z)=z-1-\log z$. The additional price derivative term
$2\chi\chi_x\Phi$ paired with the scalar score is bounded by a
small fraction of the favorable scalar square plus
$C\int q|\chi_x|^2 H^2$. The derivative of $f$ costs the same
additional term. By (1) this is at most $C_d t^{-2\kappa}E$.
All other estimates are the pointwise ones there with $\chi^2$.
In particular no derivative is taken of the score envelope.

Writing $\mathcal I=\iint qP|\nabla\log(P/R)|^2$, these bounds yield
$$
 tE'+c t\mathcal I\le
 CE[1+t b(t)(1+(tY)^{1/4})]+C_d t^{1-2\kappa}E
 +CE(Y+L)/D_d+C\int_{v\ge d}qH^2 N[S].
$$
Indeed on the low part the centered dissipation controls the full
relative gradient by dispersion weighting. On the high part use
$|B|\le C(\mathcal D+KH)$ from marginal cancellation, with
$K^2=1+N[S]/t$, to restore that gradient at the displayed cost.
Here $b$ is integrable near zero. Constants outside the explicit
cutoff error are independent of $d$.

## 4. Closure

The square-root derivative inequality and exponential moment give
$t\int q|H_x|^2\le C t\mathcal I+CE(Y+L)$.
Apply section 4 of averaged gradients to the last integral above
only on $v\ge d$. All mesh cells needed for the middle score
range meet this set. For fixed small $\epsilon$ and large $m_0$
the good-date cost is bounded by
$$
 C(\epsilon+K_0/m_0)E(Y+L)+CE(1+L)
 +o(1)(t\mathcal I+EY),
$$
with fixed large score truncation $K_0$. On discarded dates use
$CE(Y+L)$ by Jensen. Absorb the small dissipation cost, divide
by $EY$ and integrate against $dt/t$. The additional cutoff term
is integrable because $t^{1-2\kappa}/Y\le C t^{2-2\kappa}$.
The discarded dates have zero logarithmic frequency. Hence
$$
 \limsup_{t\downarrow0}\frac{\log Y(t)}{\log(1/t)}
 \le C(D_d^{-1}+\epsilon+K_0/m_0).
$$
Send $m_0$ to infinity and then $\epsilon,d$ to zero to contradict
$Y\ge c/t$. This proves equality at each date. The retained
fixed-coefficient uniqueness on positive strips and continuity
at zero identify trajectory laws.

The argument leaves (1), the global score, strip and trace inputs,
bounded ellipticity and the stated time condition on the multiplier
as restrictions. It is not a proof under (H), (L), (C) alone.
No Lean verification is claimed.

[Direction of variance layers](VARIANCE_LAYER_DIRECTION.md) replaces the second moment derivative by an outward increment test.
