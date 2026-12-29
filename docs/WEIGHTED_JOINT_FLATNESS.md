# Flatness of the joint density away from the calibrated mean

## Scope

Assume [first moment time rigidity](FIRST_MOMENT_TIME_RIGIDITY.md)
without its strengthened scalar tail condition. In particular use
(H), a joint point start, bounded elliptic coefficients, bounded
drift, the smooth bounded autonomous multiplier separated from zero,
$\operatorname{Lip}_x n\le Ct^{-\kappa}$ for $\kappa<1/2$ and the
retained global score and strip hypotheses. We do not assume the
fourth moment test of [layer classification](MULTIPLIER_LAYER_CLASSIFICATION.md)
or a second moment modulus.

Write $r=qR$ for the reference density, $G=\nabla\log r$,
$Z=(V-n)^2$, $n=R[V]$, and $h=t/(1+|x-x_0|)$.
For fixed $a>0,M<\infty$ the following holds uniformly on dyadic
price cells $I$ meeting $a\le |x-x_0|\le t^{-M}$ with length
$t^N\le d\le C_* h$ at their center, for fixed $N,C_*$:
$$
 \int_I R[Z|G|]\,dx=o(1). \tag{1}
$$
The convergence is in measure on shrinking time slabs. The score
is the **joint** score. Subtracting the marginal score in (1)
would change the assertion.

## 1. Weighted translations in price

At good dates and prices in these windows use the compact profiles
of layer classification, with the time errors in first moment
rigidity tending to zero. On every fixed scaled compact the
normalized weighted density has asymptotically constant mass:
$$
 q(t,x+wh)R(t,x+wh)[(V-n(t,x))^2]/q(t,x)\to b
$$
on an extraction, with the multiplier evaluated at the shifted
price. This follows from $Qv_*=b$ and spatial regularity of $n$.
One can also freeze the multiplier in price at $x$, since the
unweighted scalar ratios stay bounded on scaled compacts.

The stronger conclusion is constancy in factor $L^1$, even if
the unweighted profile is not constant. Set $Z_0(y)=(V(x,y)-n(t,x))^2$
and $U_w(y)=Z_0(y)r(t,x+wh,y)/q(t,x)$. For any two bounded
scaled positions $w,w'$ the Gaussian midpoint argument in
[midpoint affinity](SCALAR_MIDPOINT_AFFINITY.md) gives
$$
 \liminf\int\sqrt{U_w U_{w'}}\,dy
 \ge e^{-C(w-w')^2/A} b
$$
for each fixed $A\ge1$. Indeed the same frozen weight multiplies
all three sections of the Gaussian mixture over the final $Ah^2$.
The errors in factor $L^1$ divided by central density tend to zero
by the kernel estimate with covariance Lipschitz bound $Ct^{-\kappa}$.
Let $A$ increase to infinity. Both masses converge to $b$, so
Cauchy-Schwarz on the difference of the square roots times their
sum gives $\|U_w-U_{w'}\|_1\to0$, including when $b=0$.
This holds uniformly on scaled compacts by applying the same
argument to convergent subsequences of positions. For factor
translations use the unweighted Schur complement bound of
[conditional translations](CONDITIONAL_TRANSLATIONS.md) and
boundedness of $Z_0$. Multiplying back by the bounded scalar
ratio at the translated price preserves the estimate.
All subsequences admit this argument on the good dates. The
time conclusions in measure follow by contradiction, selecting
dates with vanishing time errors on a slightly enlarged window.

## 2. Passing to gradients

Use the local splitting and simultaneous good-date construction
in sections 1–3 of [averaged gradients](AVERAGED_CONDITIONAL_GRADIENTS.md)
with the $O(t^{-\kappa})$ modification of midpoint affinity.
These parts use transport only for the spatial covariance bound,
which follows here from the first moment hypothesis. In scaled
coordinates on a cell of length $d$, put $U=d r/q_*$ where $q_*$
is the central normalization there. For each spatial direction,
$$
 \|\partial_i U-\Delta_{\delta,i}U/\delta\|_1
 \le C\delta+o(1)
$$
on the unit price cell times the scaled factor line, at fixed
$0<\delta<1/2$. Multiply by the frozen bounded $Z_0$ in physical
factor coordinates. The weighted difference term tends to zero
by section 1. The unweighted gradient norm stays bounded, by the
same inequality with fixed step and bounded normalized mass.
Replacing $Z_0$ by the actual $Z$ therefore costs $o(1)$ since
$d(1+t^{-\kappa})\to0$. Send $\delta$ to zero and use price
comparability on the cell. The scale factors cancel to give (1).

## 3. Consequence for the entropy production

Use $P$ for the competitor section, $N_f=P+R$, $H$ for conditional
Hellinger distance, $F$ for conditional relative entropy,
$S=t|G|^2$, and write
$$
 E=\int qF,\quad Y=1+\log(1/E),\quad
 \mathcal I=\iint qP|\nabla\log(P/R)|^2 .
$$
Under a nonzero difference $c/t\le Y\le Ct^{-P_0}$ by
[two growth estimates](TWO_GROWTH.md). Let $L\ge1$ have bounded
dyadic first averages with $\int q N_f[e^{\lambda S}]\le e^L$
as there. The signed inequality of
[dispersion weighting](DISPERSION_WEIGHTED_TAIL.md), keeping
a fixed fraction of the coercive term, reads
$$
 tE'+c t\mathcal I\le CE+C\int qH^2
       \{N_f[ZS]+N_f[Z]N_f[S]\}.
$$
For each $\epsilon>0$ the first product on the same draw satisfies,
outside dates of vanishing slab fraction,
$$
 \int qH^2 N_f[ZS]\le
 \epsilon(EY+t\mathcal I)+C_\epsilon E(1+L). \tag{2}
$$

Here are details. Discard $L>Y$ and truncate $S>K(Y+L)$ at cost
$CE$ by the exponential moment for fixed large $K$. Outside
$|x-x_0|\le B\sqrt{tY}$ the Gaussian tail and Jensen cost
$CE(1+L)$ for large fixed $B$. In the interior, where
$Z\le\eta$ or $S\le\eta Y$, the cost is $C_K\eta EY$.
For the remaining event $A=\{Z>\eta,S>\eta Y\}$,
cover the region away from the center with cells of length
$d\asymp\sqrt{t/Y}$. These meet (1) with fixed polynomial exponents,
and
$$
 \fint_I R[A]\,dx\le
 \frac{\sqrt{t/Y}}{\eta^{3/2}d}\int_I R[Z|G|]\,dx=o(1).
$$
Near the center, for fixed $\eta$ and any large $m$, choose $a$
small enough that $R[Z]/\eta\le e^{-m}$ on $|x-x_0|\le2a$
outside a vanishing slab fraction, by the central variance estimate
of [averaged variance](AVERAGED_VARIANCE.md).
Thus wherever $R[A]\le e^{-m}$ the entropy tilt gives
$H^2 N_f[A]\le C F/m$. On the remaining prices the largest
exceptional cell fraction tends to zero. The interval supremum
estimate and the square-root derivative inequality of averaged
gradients bound their total $qH^2$ mass times $Y$ by
$o(1)(EY+t\mathcal I)$. This proves (2) by choosing $\eta$
small and $m$ large. On discarded dates the unrestricted
$CE(Y+L)$ bound still holds for the left side.

## 4. The surviving product involves different factor draws

For any fixed $\delta>0$ the second product satisfies
$$
 N_f[Z]N_f[S]\le
 2\delta N_f[S]+\|Z\|_\infty\,2\delta^{-1}N_f[ZS]
 +N_f[Z1_{Z>\delta}]N_f[S1_{Z\le\delta}].
$$
After integration the first term costs $C\delta E(Y+L)$.
The second is controlled by (2) with arbitrarily small tolerance
chosen after $\delta$. Thus the remaining leading cost can be
confined to a score on a near-mean draw multiplied by dispersion
on a distinct off-mean draw at the same price. The classification
of the limiting off-mean measure does not by itself control this
cross term. This is a reduction of the uniqueness problem, not
a proof of the general assertion. No Lean verification is claimed.

[Signed mean production](SIGNED_MEAN_PRODUCTION.md) retains the actual mean difference under a separate coercivity test.
