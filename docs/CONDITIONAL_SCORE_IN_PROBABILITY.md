# Conditional score control in probability

## Result

Use [the entropy barrier](ENTROPY_WINDOW_BARRIER.md) with its
ordinary reference transport hypothesis, bounded elliptic joint point
setting, ordering, strip regularity, trace and global exponential
joint score inputs. Retain the integrations by parts and cutoff
regularity of [marginal cancellation](PRICE_SCORE_CANCEL.md) and
the full target (H). Delete the numerical production threshold and
do not assume a uniform conditional exponential moment or a
conditional second moment bound under the competitor.

Write $P,R$ for competitor and reference conditional densities,
$r=qR$, $l=|x-x_0|$ and $G=\nabla_{x,y}\log R$.
For each $\delta>0$ assume
$$
 \operatorname*{ess\,sup}_x R(t,x)
 \left\{|G|>\delta(t^{-4/3}+l/t)\right\}\longrightarrow0. \tag{1}
$$
It suffices that convergence hold in measure on shrinking dyadic
time slabs. Then the one-time joint laws and the trajectory laws
coincide. A sufficient condition for (1) is
$$
 \int (|R_x|+|R_y|)\,dy\le C(1+l)^\theta/t,\qquad 0\le\theta<1.
 \tag{2}
$$
Indeed the ratio of this bound to the threshold is at most
$C_\delta t^{(1-\theta)/3}$ by splitting at $l=t^{-1/3}$.
This concerns integrated absolute derivatives of the normalized
density. No bound on a pointwise logarithmic derivative is required.
The global exponential joint score input remains important.

## 1. Production after extracting the scalar price score

Assume a difference exists. For entropy $E=\int qF$ with
$F=\mathrm{KL}(P\Vert R)$ and $y=1+\log(1/E)$, the entropy
barrier gives $y\ge c t^{-5/3}$ for all sufficiently small times.
Write $H$ for conditional Hellinger distance, $N=P+R$ and
$S=t|G|^2$. The [full scalar form](FULL_TARGET_FORM.md) and
marginal cancellation yield
$$
 tE'\le C E[1+t b(t)(1+(ty)^{1/4})]
       +C\int qH^2 N[S]\,dx . \tag{3}
$$
Here $b$ is integrable near zero. In detail the pointwise estimates
before scalar absorption in marginal cancellation use
$K(t,x)^2=1+N[|G|^2]$. No derivative of $K$ occurs. In section 5
of the scalar form retain $\int qK(t,x)^2H^2$ in both the
square-root derivative bound and the residual estimate instead
of factoring out a spatial supremum. The same small form tolerance
absorbs the dissipation. The term with $b$ uses only $H^2\le2$,
$\int q H^2\le E$ and the scalar Gaussian tail, as there.

For some fixed $\lambda>0$,
$$
 \int q N[e^{\lambda S}]\,dx\le e^{L(t)}
$$
where $L\ge1$ has bounded dyadic first averages. Indeed the
joint score under both laws has this property by
[two growth estimates](TWO_GROWTH.md). The marginal score
$\partial_x\log q=R[\partial_x\log r]$ inherits it by Jensen.
Subtract and use Cauchy-Schwarz, reducing the exponent.
Consequently the last integral in (3) is at most $CE(y+L)$
by Jensen with weight $qH^2 N$ of mass at most $2E$.

## 2. Transfer of rare reference events

Put $U=y+L$. Fix $M$ so large that on $l>M\sqrt{ty}$ the
scalar probability is bounded by $C e^{-4y}$. This part of
$\int qH^2 N[S]$ costs at most $CE(1+L)$ by Jensen on the tail
and $H^2\le2$. On the remaining prices,
$$
 t^{-4/3}+l/t\le C_M\sqrt{y/t}
$$
by the barrier. Fix $\epsilon>0$. The portion $S\le\epsilon U$
costs at most $2\epsilon U E$. For $S>K U$ the contribution
is at most $CE$ by the global exponential moment and $H^2\le2$
if $K$ is sufficiently large, fixed independently of $\epsilon$.

On the middle range let $A=\{S>\epsilon U\}$. By (1), for any
fixed $m>1$ and outside dates of vanishing slab fraction,
$R[A]\le e^{-m}$ uniformly on the remaining prices. The entropy
inequality at tilt $m$ gives
$$
 P[A]\le(F+\log 2)/m,\qquad
 H^2 N[A]\le C F/m,
$$
since $H^2\le\min(2,F)$. Thus the middle contribution is at most
$C K U E/m$. This step needs no convergence rate in (1). On
exceptional dates use the unrestricted $CE(y+L)$ estimate above.

## 3. Contradiction and a density example

Divide (3) by $E y$. The low and middle terms contribute at most
$C(\epsilon+K/m)(1+L/y)$ to $-t(\log y)'$ on good dates.
The exceptional dates have zero logarithmic frequency by dyadic
summation. All terms with $(1+L)/y$ are integrable against $dt/t$
by the barrier and dyadic averages. The term
$b(t)(1+(ty)^{1/4})/y$ is integrable against $dt$ since $y\ge1$.
Backward integration therefore gives
$$
 \limsup_{t\downarrow0}\log y(t)/\log(1/t)
 \le C(\epsilon+K/m).
$$
Send $m$ to infinity and $\epsilon$ to zero to contradict the
barrier. The retained strip argument gives equality at every date
and then equality of the trajectory laws.

For a concrete sufficient density test, suppose $R$ is unimodal
in factor with height at most $C(1+l)^\theta/t$ and satisfies
$R_x=-\partial_y(vR)$ with $v$ bounded and
$|v_y|\le C(1+l)^\theta/t$. Then $\int|R_y|$ is twice the height
and the product rule proves (2). This example verifies only the
density implication. Neither (1) nor the other joint hypotheses
have been derived from (H), (L), (C). The argument is analytical
and has not been checked in Lean.

[Conditional translations](CONDITIONAL_TRANSLATIONS.md) proves finite translation bounds and a separate derivative criterion.
