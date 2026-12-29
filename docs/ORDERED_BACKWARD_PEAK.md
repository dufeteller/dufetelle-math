# Backward persistence for measurable time changes of a fixed profile

Use [backward persistence](BACKWARD_PEAK.md) with its full scalar
target (H), joint point start, bounded elliptic joint hypotheses,
bounded drift, global score, comparison, trace and strip inputs.
Replace the smooth autonomous multiplier hypothesis by the following.
All retained primitive spatial bounds used in the comparison and
kernel estimates still apply.

* There is a bounded Lipschitz function $F(x,y)$ independent of time.
  On its closed range interval write $V(t,x,y)=\Phi(t,x,F(x,y))$.
  The values are bounded above and separated from zero. The maps
  in the last argument are uniformly Lipschitz and increasing with
  a common strict modulus: for every attainable separation $r>0$,
  $\Phi(t,x,z')-\Phi(t,x,z)\ge c_r>0$ whenever $z'-z\ge r$.
  No time continuity is required.
* Both $n=R[V]$ and $f=R[F]$ have price Lipschitz constants at most
  $Ct^{-\kappa}$, $0\le\kappa<1/2$. For the kernel step it suffices
  that the calibrated reference covariance have this spatial bound.
  There is no spatial modulus imposed on the second moment.

Then the variance conclusion holds for $2M(1-\alpha)<1-2\kappa$,
with exactly the same conditional uniqueness threshold as in
backward persistence. This also covers a common decreasing orientation
by negating $F$. The factor profile need not be monotone in $y$.
The new assumptions are sufficient conditions, not deductions from
the general hypotheses.

## 1. Quantities that persist through time jumps

Put $w=\operatorname{Var}_R F$ and
$p=\operatorname{Cov}_R(F,V)/n$. For constants uniform in time,
$$
 0\le p\le Cw,\qquad v=\operatorname{Var}_R V\le Cw,\qquad
 w\ge d>0\ \Longrightarrow\ p\ge c(d)>0 .
$$
Indeed use two independent draws of $F$. The expected squared
difference is $2w$. At $w\ge d$ the probability of separation at
least $\sqrt d$ is at least $d/(\operatorname{osc}F)^2$ in the
nonconstant case. Use the strict modulus on this event in the
covariance identity. A constant profile needs no argument.
A lower Lipschitz bound is unnecessary.

## 2. Excess mean estimates with a Lipschitz test

On each slab and enlarged shell of the linked proof, use one fixed
spatial mollification $G$ of $F$ at radius $H=s/L$, so the uniform
error is $O(H)$, the gradient bounded and the Hessian $O(1/H)$.
Let $N$ be the excess mean of $G$. With $U$ as in the
[second excess budget](SECOND_EXCESS_BUDGET.md), the product identity
of [excess flux](EXCESS_LEVEL_FLUX.md) gives
$$
 |N-f|\le C(H+s^{-\kappa}U),\quad
 |N_t-kp|\le C\{k(H+s^{-\kappa}U)+g+1/H\}.
$$
Indeed replacing $G$ by $F$ in the threshold product with $V/n$
costs $O(H)$, and the product generator costs $O(g+1/H)$.
Since $U=O(s)$ and $g\le Csk$, on any interval $J$ in the slab
$$
 \left|f(\sup J,z)-f(\inf J,z)-\int_J kp\,du\right|
 \le C\{s^{1-\kappa}(1+\int_J k\,du)+|J|/H\}. \tag{2}
$$
In particular the extra error on intervals of length $O(R^2H^2)$
is $O(R^2H)$ for $R\ge1$. This tends to zero uniformly in the
window since $s^{1-\kappa}R^2=o(1)$ for $R\lesssim L^{1-\alpha}$.
On short intervals of length $H^2$ it is $O(H)=o(H^2/B^2)$.

Integrate the sharper estimate with $U$ as in the second excess
budget. The additional slab costs are at most
$C H L^3/s+C sL/H=O(L^2)$ by the integrated scalar clock bound.
Hence $\iint kp\le C s^{-\kappa}L^2$ on the enlarged shell.
Neither estimate differentiates the map $\Phi$ in time.

## 3. Transfer and return to the covariance

Start from $w(t,l)\ge d$. The short persistence argument uses only
equicontinuity of the starting sections on scale $H$, followed by
a joint Gaussian lower bound. For clarity the equicontinuity here
comes directly from section 1 of
[variance layers](VARIANCE_LAYER_DIRECTION.md): the last $H^2$
Gaussian mixture has factor $L^1$ error after normalization
$O(s^{-\kappa}H)$ and bounded scaled price derivative in that norm.
Test by $F,F^2$ instead of the multiplier. This step uses no temporal
rigidity or regularity of $\Phi$ in time. The short lower bound
therefore gives $w\ge c_d$ during the last half of the short interval
at the original threshold, hence also $p\ge c_d'$.

Apply [displaced transfer](DISPLACED_THRESHOLD.md), sections 1–2,
to $kp$ and (2) with the spatial bound on $f$. A change of size
$c_d H^2/B^2$ in $f$ extends to the outward interval because
$s^{-\kappa}B=o(H^2/B^2)$. There $p\le Cw$, so the transferred
integral yields $\int_I q_{\tau_0} w\ge c_d B q_0$ at some date,
with the notation of backward persistence. Bounded $B/H$ is
counted directly from (2) and the $kp$ budget as before.

In the backward cutoff proof use $(F-m)^2$ for all constant
centers $m$ in the range interval. To justify the generator bound,
mollify $F$ at radius $B$ for this step alone. Its Hessian is
$O(1/B)$, so the cutoff product generator remains $O(B^{-2})$.
The error at either endpoint is $O(B)\Pr(Z_u\in I')=O(B^2q_0)$,
negligible against $Bq_0$. Choosing $m=f(u,l)$ after the estimate
gives $\int_{I'}q_u w\ge c_d Bq_0$ throughout the backward interval.
Since $\int_{I'}q_u\le C Bq_0$, the part with $w<\eta_d$ costs
at most half for sufficiently small fixed $\eta_d$. On the rest
$p\ge c(\eta_d)$ and $w$ is bounded, so
$\int_{I'} q_u p\ge c_d' B q_0$.

Now the fixed change and counting steps of backward persistence
apply with $kp,f$ and (2). They give vanishing slab averages for
the supremum of $w$ on the stated windows, hence for $v$.
Polynomial localization and the separate strip comparison give the
two law conclusions under the retained growth threshold.

For example on $F=\tanh y$, the maps $2+\beta(t)F^3$ with
$1/4\le\beta(t)\le1/2$ measurable have the required order modulus
since $z'^3-z^3\ge(z'-z)^3/4$ for $z'\ge z$. This illustrates the
multiplier assumption only. The reference mean and score estimates
for this example are not supplied here. No Lean check is claimed.

[Time translation bounds](TIME_TRANSLATION_PEAK.md) allow order reversals under an averaged temporal modulus.
