# Temporal rigidity of the first moment on the terminal price scale

## Scope and conclusions

Use the joint point, bounded elliptic setting of
[variance layers](VARIANCE_LAYER_DIRECTION.md) with full (H).
Take a time-independent bounded uniformly positive multiplier
$V(x,y)$ with bounded first and second spatial derivatives.
Assume only the first moment spatial bound
$\operatorname{Lip}_x n(t,\cdot)\le C t^{-\kappa}$, $0\le\kappa<1/2$.
There is no second moment regularity or one-sided increment assumption.
Keep the global reference score, strip, trace and other joint inputs
of the linked comparison. Write $h_l=t/(1+l)$ on either outward ray.

For any $a_*>0$, finite $M,K>0$, in measure on shrinking time slabs,
$$
 \sup_{a_*\le l\le t^{-M}}\sup_{0\le u\le K h_l^2}
 |n(t+u,x_l)-n(t,x_l)|\longrightarrow0. \tag{1}
$$
In consequence the limiting variance identity of variance layers
reduces to $Qv_*=\mathrm{constant}$ on these windows.

If, in addition, the scalar tail obeys
$$
 Q_t(l)\le C_{a_*} h_l q_t(l)\quad(l\ge a_*) \tag{2}
$$
for every $a_*>0$, the one-time joint laws and the trajectory
laws agree. This includes [exterior periodic targets](PERIODIC_EXTERIOR_TARGET.md)
and constant targets. Here $Q_t$ is the scalar tail, whereas $Q$
without subscript below denotes a rescaled density profile.
Conclusion (1) does not need (2).

## 1. A weighted budget

Use $C(t,l)$ for linear excess, $g=Q_t/C$, $k=aq/(2C)$,
$b=C_t/C$ with time derivative in the numerator, and
$N=E[(X_t^{\rm out}-l)_+ V]/C$ under the reference.
On a slab $[s,3s]$ and a shell $[L/2,3L]$, $L\ge1$, the
[excess flux identity](EXCESS_LEVEL_FLUX.md) gives
$$
 \int_s^{3s}\int_{L/2}^{3L} g k v\,dl\,dt\le C_0 s^{-\kappa} L^3/s,
 \qquad v=R[V^2]-n^2 . \tag{3}
$$
Indeed use $G=V$ directly. The tail mean differs from the threshold
mean by at most $C_0s^{-\kappa}/g$ by the exact mean overshoot.
The covariance is $v$ and the undivided generator error is
$O(Q_t+C)$. Thus the lower flux inequality costs
$C_0(s^{-\kappa}k+g^2+g)$ in addition to the divergence.
The cutoff integration in the linked proof yields (3).
The same bound with $L=1$ and constants depending on $a_*$
applies on the remaining compact away from zero.

We also have uniformly on these enlarged regions
$$
 |N-n|\le C_0s^{1-\kappa},\qquad
 |N_t-kv/n|\le C_0s^{1-\kappa} k . \tag{4}
$$
This follows from the uniform $O(s)$ excess-weighted overshoot
and $Q_t/(aq)=O(s)$ of [linear excess](LINEAR_EXCESS.md).
Use the continuous versions on positive strips.

## 2. A rapid change must occupy a spatial interval

Fix a good starting date $t\in[s,2s]$ of
[conditional translations](CONDITIONAL_TRANSLATIONS.md).
Write $H=s/L$, and consider the next $K' H^2$ units of time,
where $K'$ is fixed. On the enlarged shell throughout this interval
$$
 q_\tau(l)/Q_\tau(l)\le C_{K'}/H,\qquad
 g(\tau,l)\le C_{K'}/H,\qquad
 k(\tau,l)\le C_{K'}g(\tau,l)/H . \tag{5}
$$
Indeed the two-sided scalar log increment bound at the starting
date gives comparability of $q_t$ on every fixed multiple of $H$.
Gaussian upper convolution to time $\tau$ bounds $q_\tau(l)$
by $C_{K'}q_t(l)$ using the global ratio bound there.
The Gaussian lower kernel integrated over one diffusion length
gives $q_\tau(l+z)\ge c_{K'}q_t(l)$ for $0\le z\le 2H$.
Integrating on the next $H$ also gives $Q_\tau(l+z)\ge c H q_t(l)$
for $0\le z\le H$. Hence
$Q_\tau(l)\le Q_\tau(l+H)+C H q_t(l)\le C' Q_\tau(l+H)$,
where the upper convolution is used throughout the short interval.
This proves (5) since $C(\tau,l)\ge H Q_\tau(l+H)$.

Suppose a change of absolute size at least $d>0$ in (1) occurs
somewhere on $[L,2L]$. At the same two dates it has the same
sign and size at least $d/2$ on an interval of length
$c_d s^\kappa$ in the enlarged shell by the first moment bound.
On each such ray point (4) and (5) show that the change cannot
be negative for small $s$, and
$$
 \int_t^{t+K'H^2} k v\,d\tau\ge c_d .
$$
Here $K'$ is chosen to cover all the proposed durations.
The error in (4) integrates to $O(s^{1-\kappa})$ by (5).
Since $v$ is bounded, (5) and Cauchy-Schwarz give
$$
 \int_t^{t+K'H^2} g k v\,d\tau
 \ge c H \int_t^{t+K'H^2} (k v)^2\,d\tau\ge c_d/H .
$$
Integrate over the spatial interval, then over all good starting
dates having such a change. Each time is counted for at most
$K'H^2$ units of starting dates. By (3) the measure of those
dates is at most
$$
 C_d H^3 s^{-2\kappa} L^3/s=C_d s^{2-2\kappa}.
$$
Thus the exceptional fraction is $O_d(s^{1-2\kappa})$ per shell.
Summation over $O_M(1+|\log s|)$ shells proves (1), discarding
the original bad dates just once. The compact part uses the
same proof with $H=s$ and adjusted constants.

## 3. What disappears in the variance equation

On sequences of good dates satisfying (1) with error tending to
zero, use the compact profiles and frozen test identity in
[variance layers](VARIANCE_LAYER_DIRECTION.md). At each fixed
rescaled time increment $u>0$ the left coefficient
$n(t+h_l^2u,x_l)-n(t,x_l)$ tends to zero by (1). Divide by the
scalar integrated variance, bounded below by $a_-u$, first take
the profile limit and then send $u$ to zero. This proves
$(Qv_*)''=0$, so boundedness by a multiple of $Q$ and nonnegativity
on the entire line force $Qv_*$ to be constant.

Under (2) this constant vanishes. Indeed for any fixed $A>0$,
$$
 \int_0^A Q(w)\,dw
 \le\limsup\frac{Q_t(l)}{h_l q_t(l)}\le C_{a_*}.
$$
The limiting positive nonincreasing density profile therefore
tends to zero outwards. Since $v_*$ is bounded, the constant is
zero. By compactness the supremum of variance in each polynomial
window away from the origin tends to zero in slab measure.
For precision, if a fixed-height peak persisted on a positive
fraction of dates, one could select such dates with the errors
in (1) for $K=1$ tending to zero and the scalar good-date bound,
then take the profile at the peak, contradicting $v_*(0)=0$.
Boundedness gives convergence of slab averages.
[Polynomial localization](POLYNOMIAL_PRICE_WINDOWS.md), section 1,
now yields equality of joint laws at each date, then the separate
fixed-coefficient strip argument gives equality on path space.

The power estimate under (H) alone currently falls short of (2)
on escaping price windows. Without (2) a constant nonzero $Qv_*$
has not been ruled out. The first moment bound, global score,
strip conditions, bounded ellipticity and smooth autonomous
multiplier are still extra assumptions. This is an analytical
argument without Lean verification.

[Multiplier layer classification](MULTIPLIER_LAYER_CLASSIFICATION.md) replaces the strengthened hazard test by a small-variance moment condition.
